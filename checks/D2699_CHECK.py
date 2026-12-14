#!/usr/bin/env python3
"""Finite checks of adaptive space-time local-transcript splicing. Python 3 stdlib."""
from itertools import product
from collections import defaultdict, Counter
from math import log2
from random import Random

# Finite-control toy machines: three microsteps per bit; head motion, writes and
# finite control depend on the current input bit and current work bit. State also
# stores parity; final accept is selected by mode. Full normalized input read.
def make_machine(seed):
    rng=Random(seed)
    return {(q,p,x,w):(rng.randrange(3),rng.randrange(2),rng.choice((-1,0,1)))
            for q,p,x,w in product(range(3),range(3),range(2),range(2))}

def run(inp,table,mode):
    N=len(inp); tape={}; q=p=par=i=h=0; records=[]
    def sym(i): return inp[i] if i<N else 2
    for t in range(3*N):
        old=(q,p,par,i,h); w=tape.get(h,0); x=sym(i)
        q2,w2,mv=table[q,p,x,w]
        tape[h]=w2; h2=max(0,h+mv); i2=i+(p==2)
        par2=par^(x if p==2 else 0); p2=(p+1)%3
        new=(q2,p2,par2,i2,h2)
        records.append((old,new,x,sym(i2),w,w2))
        q,p,par,i,h=new
    assert i==N
    return records, (mode=='all' or (par==0 if mode=='parity' else q==0))

def decompose(inp,trace,b,off,k):
    # Region index floor((h+off)/b), with first truncated region.
    def region(h): return (h+off)//b
    mem={}; chunks=defaultdict(list); active={}; crossings=0
    def snapshot(R):
        return tuple(mem.get(h,0) if h>=0 else 0 for h in range(R*b-off,(R+1)*b-off))
    for t,(old,new,x,x2,w,w2) in enumerate(trace):
        R=region(old[-1]); R2=region(new[-1]); crossings+=R!=R2
        C=active.get(R)
        if C is None:
            C={'segments':[],'pos':[],'start':snapshot(R),'last':None,'end':None}
            chunks[R].append(C); active[R]=C
        if C['last']!=t-1 or not C['segments']:
            C['segments'].append([t,t+1,old,new,x,x2])
        else:
            C['segments'][-1][1]=t+1; C['segments'][-1][3]=new; C['segments'][-1][5]=x2
        if new[-2]>old[-2]: C['pos'].append(old[-2])
        mem[old[-1]]=w2; C['last']=t; C['end']=snapshot(R)
        if len(C['pos'])==k: active.pop(R)
    types={}; loc={}; cuts=0; intervals=0
    for R,cs in chunks.items():
        cuts+=len(cs)-1
        for j,C in enumerate(cs):
            segs=tuple(tuple(s) for s in C['segments']); intervals+=len(segs)
            pos=tuple(C['pos']); assert len(pos)<=k
            # Only snapshots across actual internal chunk cuts. Last chunk's
            # final tape is not recorded. Initial blank tape implicit.
            typ=(segs, None if j==0 else C['start'], None if j==len(cs)-1 else C['end'])
            assert tuple(z for s in segs for z in range(s[2][-2],s[3][-2]))==pos
            idx=(R,j); types[idx]=typ; loc[idx]=pos
    assert sorted(z for ps in loc.values() for z in ps)==list(range(len(inp)))
    assert cuts<=len(inp)//k
    assert intervals<=1+crossings+cuts
    return types,loc,crossings,cuts

def check_case(N,seed,mode,b,off,k):
    table=make_machine(seed); src=[]; D=defaultdict(set); C=Counter(); T=Counter()
    inputs=list(product(range(2),repeat=N)); accepted={}
    for x in inputs:
        tr,ok=run(x,table,mode); accepted[x]=ok
        if not ok: continue
        ty,loc,cross,cut=decompose(x,tr,b,off,k)
        src.append((x,ty,loc,cross,cut))
        for i,t in ty.items():
            D[i,t].add(tuple(x[z] for z in loc[i])); T[i,t]+=1
    if not src:return C
    I=set(i for i,t in D)
    uniform_k=(mode=='all' or (mode=='parity' and k<N))
    # Sum of local entropy incl. absent symbols; direct exact finite estimate.
    m=len(src); ent=0.; expected_log_product=0.
    for i in I:
        counts=[v for (j,t),v in T.items() if i==j]; counts.append(m-sum(counts))
        ent+=sum(-(v/m)*log2(v/m) for v in counts if v)
    for (i,t),A in D.items():
        if uniform_k:
            l=len(next(iter(A))); assert T[i,t]*(1<<l)<=len(A)*m
            C['local_probability_inequalities']+=1
    for x,ty,loc,cross,cut in src:
        keys=tuple(ty); choices=[D[i,ty[i]] for i in keys]
        p=1
        for A in choices:p*=len(A)
        assert p<=m
        expected_log_product+=log2(p)/m
        if p>1:C['nontrivial_product_traces']+=1
        for vs in product(*choices):
            y=[None]*N
            for i,v in zip(keys,vs):
                for z,w in zip(loc[i],v):y[z]=w
            assert None not in y and accepted[tuple(y)]
            C['spliced_inputs_verified']+=1
        C['accepted_traces']+=1
    if uniform_k:
        assert expected_log_product+ent>=N-1e-8
        C['entropy_inequalities']+=1
    C['cases']+=1
    # Every movement across an internal edge crosses exactly one of the b shifts.
    for x,tr in [(src[0][0],run(src[0][0],table,mode)[0])]:
        total=sum(sum((s[0][-1]+o)//b!=(s[1][-1]+o)//b for s in tr) for o in range(b))
        assert total==sum(s[0][-1]!=s[1][-1] for s in tr)
        C['offset_identity']+=1
    return C

if __name__=='__main__':
    C=Counter()
    for seed,mode,b,k in product(range(5),('all','parity','state'),(1,2,4),(2,3)):
        for off in range(b):C.update(check_case(6,seed,mode,b,off,k))
    print(dict(C));print('ALL ASSERTIONS PASSED')

# Explicit counterexamples to dropping interface data. The state q is a phase
# label; all moves are one-way input and unit work-head moves.
def explicit_run(inp, kind):
    N=len(inp); mem={}; records=[]; i=h=0
    def sym(j):return inp[j] if j<N else 2
    def step(q, i2,h2,w2,q2):
        nonlocal i,h
        records.append(((q,0,0,i,h),(q2,0,0,i2,h2),sym(i),sym(i2),mem.get(h,0),w2))
        mem[h]=w2;i=i2;h=h2
    if kind=='symbols':
        # region 0 stores x without consuming it; region 1 consumes x;
        # region 0 consumes y and accepts iff y equals stored x.
        step(0,0,1,inp[0],1)
        step(1,1,0,0,2)
        ok=mem[0]==inp[1]
        step(2,2,0,0,3 if ok else 4)
    else:
        # k=3: x and y are internal positions of successive local chunks.
        for q in range(N):
            w=mem.get(0,0); w2=inp[q] if q==1 else w
            if q==4:ok=w==inp[q]
            step(q,q+1,0,w2,q+1 if q<N-1 or ok else N+1)
    return records,ok

def explicit_omission(kind):
    if kind=='symbols':x=(0,0);y=(1,1);b=1;k=2;target=(1,0)
    else:x=(0,0,0,0,0,0);y=(0,1,0,0,1,0);b=1;k=3;target=(0,1,0,0,0,0)
    def ty(v):
        tr,ok=explicit_run(v,kind);assert ok
        t,loc,*_=decompose(v,tr,b,0,k)
        if kind=='symbols':t={i:(tuple(s[:4] for s in q[0]),q[1],q[2]) for i,q in t.items()}
        else:t={i:(q[0],) for i,q in t.items()}
        return t,loc
    tx,lx=ty(x);ty_,ly=ty(y)
    assert tx==ty_ and lx==ly
    assert all(tuple(target[z] for z in pos) in (tuple(x[z] for z in pos),tuple(y[z] for z in pos)) for pos in lx.values())
    assert not explicit_run(target,kind)[1]
    print('explicit counterexample omitting',kind,':',x,y,'->',target)

if __name__=='__main__':
    for kind in ('symbols','snapshots'):explicit_omission(kind)
    print('ALL EXPLICIT COUNTEREXAMPLES VERIFIED')
