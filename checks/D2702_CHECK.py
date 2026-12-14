#!/usr/bin/env python3
"""Exact finite tests for parity-rectangle obstruction; no MCSP or TM compiler."""
from itertools import combinations
from collections import Counter
from math import comb
from random import Random
R=Random(2702)
C=Counter()

def syndrome(x,b,t):
    m=(1<<b)-1
    return sum((((x>>(i*b))&m).bit_count()&1)<<i for i in range(t))

def one_gate_functions(n):
    # Exact size <=1 in AND/OR/NOT basis with free constants 0,1.
    N=1<<n; mask=(1<<N)-1
    wires=[0,mask]+[sum(((a>>j)&1)<<a for a in range(N)) for j in range(n)]
    return set(wires+[mask^a for a in wires]+[a&b for a in wires for b in wires]+[a|b for a in wires for b in wires])

for n,b,t in [(3,2,3),(3,3,2),(4,2,8),(4,4,4)]:
    N=1<<n; Y=one_gate_functions(n); V={syndrome(y,b,t) for y in Y}
    sizes=Counter(); ds={s:N+1 for s in range(1<<t)}
    for x in range(1<<N):
        s=syndrome(x,b,t); sizes[s]+=1
        d=min((x^y).bit_count() for y in Y)
        ds[s]=min(ds[s],d)
        assert d>=min((s^v).bit_count() for v in V)
        C['pointwise_distance_checks']+=1
    for s in sizes:
        assert sizes[s]==1<<(N-t)
        assert ds[s]==min((s^v).bit_count() for v in V)
        C['exact_fiber_size_and_min_distance']+=1
    print('one_gate',n,b,t,'YES',len(Y),'syndromes',len(V),'max_distance',max(ds.values()),'empty_fibers',len(sizes)-len(V))

# Exhaustive exact marginals, all cosets, all coordinate subsets of size < b.
for N,b,t in [(8,2,4),(8,3,2),(12,4,3)]:
    fibers={s:[] for s in range(1<<t)}
    for x in range(1<<N):fibers[syndrome(x,b,t)].append(x)
    for s,ws in fibers.items():
        for k in range(b):
            for I in combinations(range(N),k):
                a=Counter(sum(((x>>i)&1)<<j for j,i in enumerate(I)) for x in ws)
                assert len(a)==1<<k and set(a.values())=={len(ws)//(1<<k)}
                C['exact_marginal_checks']+=1
    # Each coordinate can be flipped in its block to match any target parity.
    for _ in range(200):
        x=R.getrandbits(N); s=R.randrange(1<<t); diff=syndrome(x,b,t)^s
        y=x^sum(1<<(i*b) for i in range(t) if diff>>i&1)
        assert syndrome(y,b,t)==s and (x^y).bit_count()==diff.bit_count()
        C['exact_distance_witnesses']+=1

# Actual sparse-set geometric bounds, random finite sets; all syndrome centers.
for t,h in [(8,2),(12,3),(16,4),(16,6)]:
    b=2; N=b*t; Y={R.getrandbits(N) for _ in range(1<<h)};V={syndrome(y,b,t) for y in Y}
    radius=t//4
    cover=set()
    offsets=[sum(1<<i for i in I) for j in range(radius+1) for I in combinations(range(t),j)]
    for v in V:cover.update(v^z for z in offsets)
    assert len(cover)<=len(Y)*sum(comb(t,j) for j in range(radius+1))
    # exact noise coupling for every pair of source syndrome and matching syndrome
    for s in V:
        y=next(y for y in Y if syndrome(y,b,t)==s)
        for _ in range(20):
            w=R.getrandbits(N); v=w^sum(1<<(i*b) for i in range(t) if syndrome(w,b,t)>>i&1)
            assert syndrome(v,b,t)==0 and syndrome(v^y,b,t)==s
            C['kernel_couplings']+=1
    C['exact_syndrome_ball_union_bounds']+=1
    print('random_set',t,h,'radius',radius,'covered',len(cover),'of',1<<t)

# Finite check in a nonvacuous asymptotic-style regime: union bound via exact integer arithmetic.
for h in range(1,101):
    t=16*h; vol=sum(comb(t,i) for i in range(t//4+1))
    assert (1<<h)*vol*(1<<h)<1<<t
    C['integer_robust_union_bounds']+=1
print(dict(C))
print('ALL ASSERTIONS PASSED')
