#!/usr/bin/env python3
"""D2700 exact finite arithmetic, recurrence, and source-rank checks (stdlib)."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt
from random import Random
from functools import lru_cache
R=Random(2700); C=Counter()

def clmul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1;b>>=1
    return v

def rem(a,p):
    while a.bit_length()>=p.bit_length():a^=p<<(a.bit_length()-p.bit_length())
    return a

def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a

def mul(a,b,p):return rem(clmul(a,b),p)
def power(a,e,p):
    v=1
    while e:
        if e&1:v=mul(v,a,p)
        a=mul(a,a,p);e>>=1
    return v

@lru_cache(None)
def irr(n):
    for p in range((1<<n)|1,1<<(n+1),2):
        x=rem(2,p);v=x;ok=True
        for _ in range(n//2):
            v=mul(v,v,p)
            if gcd(v^x,p)!=1:ok=False;break
        if ok:return p
    raise AssertionError(n)

def factors(x):
    a=2;out=[]
    while a*a<=x:
        if x%a==0:
            out.append(a)
            while x%a==0:x//=a
        a+=1
    if x>1:out.append(x)
    return out

@lru_cache(None)
def primitive(n):
    p=irr(n);order=(1<<n)-1;fs=factors(order)
    for a in range(1,1<<n):
        if all(power(a,order//f,p)!=1 for f in fs):return a
    raise AssertionError(n)

def evalp(cs,x,p):
    v=0
    for a in reversed(cs):v=mul(v,x,p)^a
    return v

def xorall(xs):
    v=0
    for x in xs:v^=x
    return v

def rank(rows):
    piv={}
    for v in rows:
        while v:
            j=v.bit_length()-1
            if j in piv:v^=piv[j]
            else:piv[j]=v;break
    return len(piv)

def matinv(A,p):
    n=len(A);a=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j]);a[i],a[j]=a[j],a[i]
        v=power(a[j][j],(1<<(p.bit_length()-1))-2,p)
        a[j]=[mul(v,x,p) for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                c=a[i][j];a[i]=[x^mul(c,y,p) for x,y in zip(a[i],a[j])]
    assert all(a[i][j]==(i==j) for i in range(n) for j in range(n))
    return [row[n:] for row in a]

@lru_cache(None)
def toom_setup(r):
    d=(2*r-2).bit_length();p=irr(d);ts=tuple(range(2*r-1))
    A=[[power(t,j,p) for j in range(2*r-1)] for t in ts]
    return p,ts,matinv(A,p)

def toom(a,b,r):
    p,ts,inv=toom_setup(r);n=max(len(a),len(b));a=list(a)+[0]*(n-len(a));b=list(b)+[0]*(n-len(b))
    def rec(a,b):
        n=len(a);assert len(b)==n
        if n<=r:
            c=[0]*(2*n-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):c[i+j]^=mul(x,y,p)
            return c
        m=(n+r-1)//r;aa=a+[0]*(r*m-n);bb=b+[0]*(r*m-n)
        vals=[]
        for t in ts:
            av=[evalp([aa[j*m+i] for j in range(r)],t,p) for i in range(m)]
            bv=[evalp([bb[j*m+i] for j in range(r)],t,p) for i in range(m)]
            vals.append(rec(av,bv))
        out=[0]*(2*r*m-1)
        for j,row in enumerate(inv):
            for i in range(2*m-1):out[j*m+i]^=xorall(mul(c,v[i],p) for c,v in zip(row,vals))
        assert not any(out[2*n-1:]);return out[:2*n-1]
    return rec(a,b)

def binprod(a,b,n,r):
    out=toom([(a>>i)&1 for i in range(n)],[(b>>i)&1 for i in range(n)],r)
    assert all(x in (0,1) for x in out)
    return sum(x<<i for i,x in enumerate(out))

def rev(a,n):return sum(((a>>i)&1)<<(n-1-i) for i in range(n))
def invseries(a,n):
    assert a&1
    b=1
    for i in range(1,n):
        if clmul(a,b)>>i&1:b^=1<<i
    assert clmul(a,b)&((1<<n)-1)==1
    return b

def fast_field(a,b,n,r):
    p=irr(n);w=binprod(a,b,n,r)
    if n==1:return w&1
    inv=invseries(rev(p,n+1),n-1)
    qr=binprod(rev(w,2*n-1)&((1<<(n-1))-1),inv,n-1,r)&((1<<(n-1))-1)
    q=rev(qr,n-1)
    rr=w^binprod(q,p,n+1,r)
    assert rr < 1<<n
    return rr

def check_fast():
    for n in (1,2,3,4,5,7,8,9,13,16,23,32):
        for r in (2,3,4,5):
            for _ in range(5):
                a=R.randrange(1<<n);b=R.randrange(1<<n)
                assert binprod(a,b,n,r)==clmul(a,b);C['Toom exact products']+=1
                assert fast_field(a,b,n,r)==mul(a,b,irr(n));C['reversal field reductions']+=1

def linear_four_russians(rows,inp,D,q):
    # Precompute XOR combinations per group and select by each matrix row.
    groups=[];cost=0
    for start in range(0,D,q):
        m=min(q,D-start);tab=[0]*(1<<m)
        for mask in range(1,1<<m):
            i=(mask&-mask).bit_length()-1
            tab[mask]=tab[mask^(1<<i)]^((inp>>(start+i))&1)
            cost+=1
        groups.append((start,m,tab))
    out=[]
    for row in rows:
        out.append(xorall(tab[(row>>s)&((1<<m)-1)] for s,m,tab in groups));cost+=len(groups)
    assert cost<=((D+q-1)//q)*((1<<q)+len(rows))
    return out

def check_bsgs():
    for n in (2,3,5,8,11):
        p=irr(n)
        for k in (2,3,7,16,31,65,100):
            m=isqrt(k-1)+1;v=(k+m-1)//m
            for _ in range(3):
                a=[R.randrange(1<<n) for _ in range(k)]+[0]*(m*v-k);x=R.randrange(1<<n)
                xp=[power(x,i,p) for i in range(m)]
                inp=sum(z<<(i*n) for i,z in enumerate(xp));rows=[]
                for j in range(v):
                    for b in range(n):
                        rows.append(sum(((mul(a[j*m+i],1<<t,p)>>b)&1)<<(i*n+t) for i in range(m) for t in range(n)))
                out=linear_four_russians(rows,inp,m*n,max(1,(v*n).bit_length()-1))
                A=[sum(out[j*n+b]<<b for b in range(n)) for j in range(v)]
                assert all(A[j]==evalp(a[j*m:(j+1)*m],x,p) for j in range(v))
                assert evalp(A,power(x,m,p),p)==evalp(a,x,p)
                C['BSGS and linear synthesis']+=1

@lru_cache(None)
def recurrence(j,K):
    n=j+1;p=irr(n);alpha=primitive(n);cs=[1]
    for i in range(K):
        root=power(alpha,i,p)
        for _ in range(n):
            dst=[0]*(len(cs)+1)
            for z,c in enumerate(cs):dst[z]^=mul(root,c,p);dst[z+1]^=c
            cs=dst;root=mul(root,root,p)
    assert len(cs)==n*K+1 and cs[-1]==1 and all(v in (0,1) for v in cs)
    assert all(evalp(cs,power(alpha,i,p),p)==0 for i in range(K))
    return tuple(cs)

def rows_source(j,k):
    n=j+1;p=irr(n);alpha=primitive(n);rows=[]
    for t in range(1<<j):
        x=power(alpha,t,p)
        row=sum((mul(1<<b,power(x,i,p),p)&1)<<(i*n+b) for i in range(k) for b in range(n))
        rows.append(row)
    return rows

def verify_direct(bits,cs):
    d=len(cs)-1
    return all(xorall(c&bits[t+i] for i,c in enumerate(cs))==0 for t in range(max(0,len(bits)-d)))

def verify_sweep(bits,cs):
    # Work cells have two constant tracks (coefficient, previous bit); one head.
    # Count unit movements only, not a full TM compilation.
    d=len(cs)-1;mem=[[cs[d-1-i],0] for i in range(d)];ok=True;head=0;moves=0
    for t,bit in enumerate(bits):
        acc=0;carry=bit
        for i in range(d):
            assert head==i;coeff,old=mem[head];acc^=coeff&old
            mem[head][1]=carry;carry=old
            if i+1<d:head+=1;moves+=1
        if t>=d and acc!=bit:ok=False
        while head>0:head-=1;moves+=1
    assert moves<=2*d*len(bits)
    return ok,moves

def ceilroot(x):
    y=isqrt(x);return y+(y*y<x)

def Kphase(j,mu):
    val=mu*(j+2*ceilroot(j+1)+4)
    return min(1<<j,1<<(val.numerator//val.denominator))

def target(n,mu):
    val=mu*n;return 1<<(val.numerator//val.denominator)

def check_phase():
    for j in range(0,7):
        for k in range(1,min(4,1<<j)+1):
            cs=recurrence(j,k);rows=rows_source(j,k);C['binary recurrence polynomials']+=1
            for i in range(k*(j+1)):
                bits=[(row>>i)&1 for row in rows]
                assert verify_direct(bits,cs);assert verify_sweep(bits,cs)[0]
                C['recurrence basis sequences']+=1
            sets=combinations(range(1<<j),k) if j<=4 else (R.sample(range(1<<j),k) for _ in range(80))
            for s in sets:
                assert rank(rows[i] for i in s)==k;C['local source rank checks']+=1
    # Count exact recurrence languages for small sizes and test sweep on arbitrary strings.
    for j,k in ((2,1),(3,1),(3,2),(4,1),(4,2)):
        cs=recurrence(j,k);d=len(cs)-1;L=1<<j;count=0
        for x in range(1<<L):
            bits=[(x>>i)&1 for i in range(L)]
            ok=verify_direct(bits,cs);count+=ok
            if x<100 or x%199==0:
                assert verify_sweep(bits,cs)[0]==ok;C['sweep vs direct arbitrary strings']+=1
        assert count==1<<min(d,L);C['exhaustive language counts']+=1
        if d<L:assert not verify_direct([0]*(L-1)+[1],cs);C['single-spike rejection']+=1
    for n in range(1,1000):
        for mu in (Fraction(1,1000),Fraction(1,100),Fraction(1,4),Fraction(1,2)):
            k=target(n,mu)
            for j in range(max(0,n-ceilroot(n)),n):
                assert Kphase(j,mu)>=min(k,1<<j);C['phase cap inequalities']+=1
    # Global independent-phase source, small finite n. Earlier phases need not pass.
    for n in range(4,10):
        mu=Fraction(1,4);k=target(n,mu);rows=[1];offset=1;bits=[R.randrange(2)]
        for j in range(n):
            kj=min(k,1<<j);rr=rows_source(j,kj);seed=R.randrange(1<<(kj*(j+1)))
            bb=[(row&seed).bit_count()&1 for row in rr];bits+=bb
            if j>=n-ceilroot(n):
                assert verify_sweep(bb,recurrence(j,Kphase(j,mu)))[0];C['checked global phase passes']+=1
            rows.extend(row<<offset for row in rr);offset+=kj*(j+1)
        assert len(rows)==len(bits)==1<<n
        for _ in range(100):
            s=R.sample(range(1<<n),k);assert rank(rows[i] for i in s)==k;C['global source rank checks']+=1

if __name__=='__main__':
    check_fast();check_bsgs();check_phase()
    print(dict(C));print('ALL ASSERTIONS PASSED')

# The final barrier is simpler than the phase experiment: copy the input to
# the one work tape, determine N, and slide the recurrence coefficients along
# the stationary input. This avoids any assumption of a pre-supplied length.
def verify_sliding(bits,cs):
    d=len(cs)-1;N=len(bits)
    if d>=N:return True,0
    # Tracks share the same physical head. None is a delimiter/blank.
    inp=list(bits);coeff=[None]*N
    for i in range(d):coeff[i]=cs[i]
    head=0;moves=0
    for t in range(d,N):
        start=t-d
        assert head==start
        acc=0
        for i in range(start,t):
            assert head==i and coeff[head] is not None
            acc^=coeff[head]&inp[head]
            head+=1;moves+=1
        assert head==t
        if acc!=inp[head]:return False,moves
        if t+1==N:return True,moves
        # Return to left edge, then shift coefficients right using a carry.
        while head>start:head-=1;moves+=1
        carry=None
        for i in range(start,t+1):
            assert head==i
            old=coeff[head];coeff[head]=carry;carry=old
            if i<t:head+=1;moves+=1
        assert carry is None
        while head>start+1:head-=1;moves+=1
        assert coeff[start] is None and all(coeff[start+1+i]==cs[i] for i in range(d))
    return True,moves

def count_length_halving(N):
    active=[1]*N;rounds=0
    if N==0:return None
    while True:
        parity=0;atleast2=False;seen=False
        for i,b in enumerate(active):
            if not b:continue
            if seen:atleast2=True
            seen=True;parity^=1
            if parity:active[i]=0
        if not atleast2:return rounds
        if parity:return None
        rounds+=1

def check_final_barrier():
    for N in range(0,1025):
        n=count_length_halving(N)
        assert n==(N.bit_length()-1 if N and N&(N-1)==0 else None)
        C['unknown-length halving checks']+=1
    for n in range(2,11):
        for k in (1,2,3,5):
            if k>1<<n:continue
            cs=recurrence(n,k);rows=rows_source(n,k);d=len(cs)-1;N=len(rows)
            for _ in range(8):
                seed=R.randrange(1<<(k*(n+1)));bits=[(row&seed).bit_count()&1 for row in rows]
                ok,moves=verify_sliding(bits,cs);assert ok and moves<=4*d*N
                C['global recurrence source passes']+=1
                # Exact rank of a random k-tuple of distinct addresses.
                s=R.sample(range(N),k);assert rank(rows[i] for i in s)==k;C['single-global-source rank checks']+=1
                bits[R.randrange(N)]^=1
                ok2,moves=verify_sliding(bits,cs);assert ok2==verify_direct(bits,cs) and moves<=4*d*N
                C['sliding verifier corrupted strings']+=1
            if d<N:
                bits=[0]*(N-1)+[1];assert not verify_sliding(bits,cs)[0];C['global simple YES spike rejected']+=1
    for n,k in ((2,1),(3,1),(3,2),(4,1),(4,2)):
        cs=recurrence(n,k);d=len(cs)-1;N=1<<n;count=0
        for x in range(1<<N):
            bits=[(x>>i)&1 for i in range(N)]
            ok=verify_direct(bits,cs);count+=ok
            if x<100 or x%199==0:
                assert verify_sliding(bits,cs)[0]==ok;C['sliding vs exact exhaustive sample']+=1
        assert count==1<<min(d,N);C['global exact recurrence language counts']+=1

if __name__=='__main__':
    check_final_barrier()
    print({k:v for k,v in C.items() if k in ('unknown-length halving checks','global recurrence source passes','single-global-source rank checks','sliding verifier corrupted strings','global simple YES spike rejected','sliding vs exact exhaustive sample','global exact recurrence language counts')})
    print('ALL FINAL BARRIER ASSERTIONS PASSED')

# Independent finite witness-choice stress test for the nondeterministic
# extension of D2699. This tests product closure, not an asymptotic bound.
def check_nondet():
    from itertools import product
    from collections import defaultdict
    from D2699_CHECK import decompose
    for seed in range(6):
        rng=Random(810+seed);N=4
        table={(q,p,x,w,c):(rng.randrange(3),rng.randrange(2),rng.choice((-1,0,1)))
               for q,p,x,w,c in product(range(3),range(2),range(2),range(2),range(2))}
        def run(x,coins):
            tape={};q=p=par=i=h=0;records=[]
            def sym(z):return x[z] if z<N else 2
            for c in coins:
                old=(q,p,par,i,h);a=sym(i);w=tape.get(h,0)
                q2,w2,mv=table[q,p,a,w,c];tape[h]=w2
                i2=i+(p==1);h2=max(0,h+mv);par2=par^(a if p==1 else 0);p2=1-p
                new=(q2,p2,par2,i2,h2);records.append((old,new,a,sym(i2),w,w2));q,p,par,i,h=new
            assert i==N
            return records, q==0 and par==0
        paths=list(product(range(2),repeat=2*N));src={};accepted=set()
        for x in product(range(2),repeat=N):
            rng.shuffle(paths)
            for coins in paths:
                tr,ok=run(x,coins)
                if ok:src[x]=tr;accepted.add(x);break
        for b,k in product((1,2,3),(1,2,3)):
            for off in range(b):
                typ={};local={};P=defaultdict(set)
                for x,tr in src.items():
                    ty,loc,*_=decompose(x,tr,b,off,k);typ[x]=ty;local[x]=loc
                    for i,t in ty.items():P[i,t].add(tuple(x[z] for z in loc[i]))
                for x,ty in typ.items():
                    ids=list(ty);loc=local[x]
                    for opts in product(*(P[i,ty[i]] for i in ids)):
                        y=[None]*N
                        for i,vals in zip(ids,opts):
                            for pos,v in zip(loc[i],vals):y[pos]=v
                        assert tuple(y) in accepted;C['nondet witness splices']+=1
                C['nondet finite cases']+=1

if __name__=='__main__':
    check_nondet()
    print({k:v for k,v in C.items() if k.startswith('nondet')})
    print('ALL NONDETERMINISTIC SPLICING ASSERTIONS PASSED')

# Error-tolerant variant: sparse recurrence residuals, not error correction.
def residual(bits,cs):
    d=len(cs)-1
    return tuple(xorall(c&bits[t+i] for i,c in enumerate(cs)) for t in range(max(0,len(bits)-d)))

def check_residual():
    from math import comb
    for n in (3,4):
        cs=recurrence(n,1);D=len(cs)-1;N=1<<n;seen=set();hist=Counter()
        for x in range(1<<N):
            bits=tuple((x>>i)&1 for i in range(N));rr=residual(bits,cs)
            key=(bits[:D],rr);assert key not in seen;seen.add(key);hist[sum(rr)]+=1
        assert all(hist[w]==(1<<D)*comb(N-D,w) for w in range(N-D+1))
        C['residual bijection and weight histograms']+=1
    for n in range(4,10):
        for k in (1,2,3):
            cs=recurrence(n,k);D=len(cs)-1;N=1<<n;rows=rows_source(n,k)
            for _ in range(10):
                seed=R.randrange(1<<(k*(n+1)));bits=[(row&seed).bit_count()&1 for row in rows]
                assert sum(residual(bits,cs))==0
                u=R.randrange(1,5)
                for i in R.sample(range(N),u):bits[i]^=1
                assert sum(residual(bits,cs))<=u*(D+1);C['residual sparse edits']+=1

if __name__=='__main__':
    check_residual()
    print({k:v for k,v in C.items() if k.startswith('residual')})
    print('ALL RESIDUAL ASSERTIONS PASSED')
