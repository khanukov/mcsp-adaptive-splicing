"""Small independent regression checks for the aligned-row argument."""
from itertools import product
from collections import Counter

def check_rows():
    checked = 0
    for n in range(1, 13):
        for flags in product((0, 1), repeat=n):
            changes = {i for i in range(1, n) if flags[i-1] != flags[i]}
            for p in range(1, n + 1):
                hit = {i // p for i, v in enumerate(flags) if v}
                exceptions = {i // p for i in changes} | {n // p}
                assert all(all(flags[q*p:(q+1)*p]) for q in hit - exceptions)
                assert len(hit)*p <= sum(flags) + (len(changes)+1)*p
                checked += 1
    return checked

def mul(a, b):
    # GF(8), binary polynomial basis modulo X^3 + X + 1.
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return result

def check_field():
    field = range(8)
    checked = 0
    for x, y in product(field, repeat=2):
        if x == y:
            continue
        values = Counter()
        for a, b in product(field, repeat=2):
            u, v = a ^ mul(b, x), a ^ mul(b, y)
            values[u & 3, v & 3] += 1
            # Recover all bits of a + b*x with the subset sum wiring.
            for i in range(3):
                s = 0
                for l in range(3):
                    for coeff, power in [(a, 1), (b, x)]:
                        if (mul(coeff, 1 << l) >> i) & 1:
                            s ^= (power >> l) & 1
                assert s == (u >> i) & 1
                checked += 1
        assert len(values) == 16 and set(values.values()) == {4}
    return checked

def check_sizes():
    count = 0
    for n in [64, 65, 80, 100, 128, 256, 512, 1024]:
        for size in [2**21*n**3, n**7, 2**(n//2), 2**n//(64*n)]:
            if not 2**21*n**3 <= size <= 2**n//(64*n):
                continue
            r = size // (64*n*n)
            g = r.bit_length()-1
            p = 2**(n.bit_length()-1)
            b = g*r*p//32
            assert 1 <= g <= n and 2**g <= r
            assert size.bit_length()-1 <= 4*g
            assert 4096*n <= b <= size and size*g < 16384*n*b
            assert 38*n*n*r+7*n*n <= size
            count += 1
    return count

if __name__ == '__main__':
    print('Row masks and widths:', check_rows(), 'field bits:', check_field(),
          'parameter sets:', check_sizes())
