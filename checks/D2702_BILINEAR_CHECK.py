#!/usr/bin/env python3
"""Checks the fixed-seed tensor contraction and grouped-XOR implementation.
Uses elementary basis tensors and Karatsuba for finite tests, not AG rank construction.
"""
from random import Random
from collections import Counter
from math import isqrt
R=Random(270202); C=Counter()
MOD={2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011,7:0b10000011,8:0x11b}
def red(x,p):
    while x.bit_length()>=p.bit_length(): x^=p<<(x.bit_length()-p.bit_length())
    return x
def mul(x,y,p):
    z=0
    while y:
        if y&1:z^=x
        y>>=1;x<<=1
    return red(z,p)
def par(x):return x.bit_count()&1
# Symbolic Karatsuba tensor: linear input forms represented as bit masks;
# output vector is a polynomial before reduction. 3^log2(padded n) terms.
def tensor(n,p):
    m=1<<(n-1).bit_length()
    def rec(forms):
        l=len(forms)
        if l==1:return [(forms[0],1)]
        h=l//2; A=forms[:h]; B=forms[h:]
        return ([(a,c^(c<<h)) for a,c in rec(A)]+
                [(a,(c<<h)^(c<<(2*h))) for a,c in rec(B)]+
                [(a,c<<h) for a,c in rec([a^b for a,b in zip(A,B)])])
    return [(a,red(c,p)) for a,c in rec([1<<i if i<n else 0 for i in range(m)]) if a and red(c,p)]
def tmul(x,y,terms):
    z=0
    for a,c in terms:
        if par(x&a)&par(y&a):z^=c
    return z
# Model grouped XOR matrix application with explicit subset tables and counts.
def grouped(rows,u,m):
    L=max(1,m.bit_length()-1); parts=[]; gates=0
    for off in range(0,m,L):
        z=min(L,m-off); vals=[0]
        for i in range(z):
            v=(u>>(off+i))&1
            vals += [a^v for a in vals];gates+=1<<i
        parts.append((off,z,vals))
    outputs=[]
    for row in rows:
        r=0
        for off,z,vals in parts:
            r^=vals[(row>>off)&((1<<z)-1)];gates+=1
        outputs.append(r)
    return outputs,gates

def direct(a,x,p,ell):
    z=0
    for c in reversed(a):z=mul(z,x,p)^c
    return par(z&ell)

def contracted(a,x,p,ell,terms):
    k=len(a);m=isqrt(k-1)+1;q=(k+m-1)//m
    ap=a+[0]*(m*q-k);u=[1];v=[1]
    for _ in range(m):u.append(mul(u[-1],x,p))
    for _ in range(q-1):v.append(mul(v[-1],u[m],p))
    out=0; gatecount=0
    for l,c in terms:
        uvec=sum(par(l&u[i])<<i for i in range(m))
        rows=[sum(par(ell&mul(ap[j*m+i],c,p))<<i for i in range(m)) for j in range(q)]
        z,g=grouped(rows,uvec,m);gatecount+=g
        for j in range(q):
            assert z[j]==par(rows[j]&uvec);C['grouped_matrix_row_checks']+=1
            out^=z[j]&par(l&v[j]);gatecount+=2
    return out,gatecount

for n,p in MOD.items():
    terms=tensor(n,p)
    for x in range(1<<n):
        for y in range(1<<n):
            assert tmul(x,y,terms)==mul(x,y,p);C['exhaustive_karatsuba_tensor_products']+=1
    for k in (1,2,3,5,7,9,16,17,31,33):
        a=[R.randrange(1<<n) for _ in range(k)];ell=R.randrange(1,1<<n)
        for _ in range(12):
            x=R.randrange(1<<n);f,g=contracted(a,x,p,ell,terms)
            assert f==direct(a,x,p,ell);C['contracted_polynomial_vs_horner']+=1
    print('n',n,'tensor_terms',len(terms))
print(dict(C));print('ALL ASSERTIONS PASSED')
