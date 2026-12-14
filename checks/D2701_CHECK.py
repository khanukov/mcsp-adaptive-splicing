#!/usr/bin/env python3
"""Exact finite checks of reversible-recurrence sparse-error decoding.
This is a mathematical reference algorithm, not a compiled physical TM.
"""
from itertools import product, combinations
from collections import Counter
from random import Random
R=Random(2701); C=Counter()

def rec_solve(w,d):
    # c[0]=c[d]=1, unknown c[1..d-1], all available equations.
    m=d-1; basis={}
    for t in range(len(w)-d):
        a=sum(w[t+j]<<(j-1) for j in range(1,d))
        rhs=w[t]^w[t+d]
        while a:
            p=a.bit_length()-1
            if p not in basis:
                basis[p]=(a,rhs);break
            b,v=basis[p];a^=b;rhs^=v
        if not a and rhs:return None
    x=0
    for p,(a,rhs) in sorted(basis.items()):
        if ((a&x).bit_count()&1)^rhs:x|=1<<p
    c=(1,)+tuple((x>>i)&1 for i in range(m))+(1,)
    assert all(sum(c[j]*w[t+j] for j in range(d+1))%2==0 for t in range(len(w)-d))
    return c

def generate(c,ini,n):
    d=len(c)-1;w=list(ini[:n]);assert len(ini)==d
    while len(w)<n:
        w.append(sum(a*b for a,b in zip(c[:-1],w[-d:]))%2)
    return tuple(w)

def normalize(w,c,offset):
    d=len(c)-1;ini=list(w[:d]);assert len(w)>=d
    for _ in range(offset):
        old=sum(c[j]*ini[j-1] for j in range(1,d+1))%2
        ini=[old]+ini[:-1]
    return generate(c,ini,2*d)

def recover_block(w,d,u):
    assert len(w)>=2*d*(2*u+1)
    vote=None;cnt=0
    for j in range(2*u+1):
        t=2*d*j; win=w[t:t+2*d];c=rec_solve(win,d)
        key=None if c is None else normalize(win,c,t)
        if cnt==0:vote=key;cnt=1
        elif key==vote:cnt+=1
        else:cnt-=1
    if vote is None:return None
    c=rec_solve(vote,d);assert c is not None
    return generate(c,vote[:d],len(w))

def decode(w,d,u,b=1):
    assert len(w)%b==0
    l=len(w)//b;out=[];distance=0
    for i in range(b):
        x=w[i*l:(i+1)*l];z=recover_block(x,d,u)
        if z is None:return False
        distance+=sum(a!=b for a,b in zip(x,z))
        if distance>u:return False
        out.extend(z)
    return True

def code(d,n):
    return {generate((1,)+c+(1,),a,n) for c in product(range(2),repeat=d-1) for a in product(range(2),repeat=d)}

def bitword(x):return sum(v<<i for i,v in enumerate(x))
def test_case(d,u,b,l,exhaustive):
    zs=code(d,l);n=b*l;cs=[sum(bitword(z)<<(i*l) for i,z in enumerate(zs_)) for zs_ in product(zs,repeat=b)]
    assert len(cs)==len(set(cs)) and len(zs)<=2**(2*d-1)
    for z in zs:
        for t in range(l-2*d+1):
            w=z[t:t+2*d];c=rec_solve(w,d);assert c is not None
            assert normalize(w,c,t)==z[:2*d];C['clean windows canonical reconstruction']+=1
    for z1,z2 in combinations(zs,2):
        assert all(z1[t:t+2*d]!=z2[t:t+2*d] for t in range(l-2*d+1))
        C['distinct reversible words no common clean window']+=1
    def check(x,expected=None):
        w=tuple((x>>i)&1 for i in range(n))
        brute=any((x^z).bit_count()<=u for z in cs)
        assert expected is None or brute==expected
        assert decode(w,d,u,b)==brute,(d,u,b,l,x,brute)
        C['exact decoder vs brute-force']+=1
    if exhaustive:
        for x in range(1<<n):check(x)
    else:
        for z in cs:
            check(z,True)
            for i in range(n):check(z^(1<<i),True)
            if u>=2:
                for i,j in R.sample(list(combinations(range(n),2)),min(12,n*(n-1)//2)):
                    check(z^(1<<i)^(1<<j),True)
        for _ in range(700):check(R.getrandbits(n))
    print('case',d,u,b,l,'codewords',len(cs),'exhaustive',exhaustive)

for args in [(1,1,1,6,True),(2,1,1,12,True),(3,1,1,18,False),(2,2,1,20,False),(2,1,2,12,False),(3,2,2,30,False)]:
    test_case(*args)

# Independently exercise field-source and index variants.
def mul(a,b,p):
    out=0
    while b:
        if b&1:out^=a
        b>>=1;a<<=1
        if a.bit_length()>=p.bit_length():a^=p
    return out

def primitive_powers(m):
    q=1<<m
    for p in range(q|1,2*q,2):
        a=1;out=[];seen=set()
        for _ in range(q-1):
            if a in seen or not a:break
            seen.add(a);out.append(a);a=mul(a,2,p)
        if len(out)==q-1 and a==1:return p,out
    raise AssertionError('no primitive polynomial found')

n=8;N=1<<n;p,pows=primitive_powers(n+1);q=len(pows);k=2;d=k*(n+1)
print('field modulus',hex(p),'primitive orbit size',q)
def field_source(coeff,a,b,l):
    return tuple((__import__('functools').reduce(int.__xor__,(mul(v,pows[(i*(a*t+b))%q],p) for i,v in enumerate(coeff)),0))&1 for t in range(l))

for _ in range(80):
    coeff=[R.randrange(q+1) for _ in range(k)]
    base=field_source(coeff,1,0,N)
    assert rec_solve(base,d) is not None
    zz=list(base);z=R.randrange(N);zz[z]^=1
    assert decode(tuple(zz),d,1);C['genuine field sources with sparse errors']+=1
    a=R.randrange(q);b=R.randrange(q)
    v=field_source(coeff,a,b,N)
    assert rec_solve(v,d) is not None
    vv=list(v);vv[R.randrange(N)]^=1
    assert decode(tuple(vv),d,1);C['unknown strides and shifts with sparse errors']+=1
    # Two independently shifted/strided blocks, and arbitrary ordering of them.
    blocks=[field_source(coeff,R.randrange(q),R.randrange(q),N//2) for _ in range(2)]
    R.shuffle(blocks);vv=list(blocks[0]+blocks[1]);vv[R.randrange(N)]^=1
    assert decode(tuple(vv),d,1,2);C['piecewise field-source decodings']+=1

# A dense F2-affine permutation is not covered by the recurrence argument.
# Search for an explicit counterexample at the same n, k, d, record matrix and seed.
for tries in range(100):
    rows=[1<<i for i in range(n)]
    for _ in range(6*n):
        i,j=R.sample(range(n),2);rows[i]^=rows[j]
    b=R.randrange(N)
    perm=[b^sum(((x&r).bit_count()&1)<<j for j,r in enumerate(rows)) for x in range(N)]
    assert len(set(perm))==N
    coeff=[R.randrange(q+1) for _ in range(k)]
    base=field_source(coeff,1,0,N);zz=tuple(base[t] for t in perm)
    if rec_solve(zz,d) is None:
        print('dense affine counterexample: coeff=',coeff,'rows=',rows,'b=',b,'degree cap=',d)
        C['dense affine non-coverage counterexample']+=1;break
else:raise AssertionError('no dense affine counterexample found')

# A simple threshold truth table is outside the new language even though all
# perturbations of recurrence words of weight <=u are included.
for d,u,b in [(1,1,1),(2,1,2),(3,2,2),(5,3,4),(18,1,2),(12,5,3)]:
    l=2*d*(2*u+1); w=(0,)*(b*l-u-1)+(1,)*(u+1)
    assert not decode(w,d,u,b)
    C['rejected simple interval indicators']+=1
print(dict(C));print('ALL ASSERTIONS PASSED')
