import argparse
from collections import Counter
from math import comb
from time import monotonic

parser = argparse.ArgumentParser()
parser.add_argument('limit', type=int)
args = parser.parse_args()
started = monotonic()
binomials = [[comb(s + d, d) for d in range(10)] for s in range(9 * args.limit + 1)]
visited = [0] * (args.limit + 1)
fixed = []
key = [0] * 10


def visit(first, length, digit_sum, coefficient):
    if length:
        visited[length] += 1
        if coefficient % 9 == digit_sum % 9:
            text = str(coefficient).replace('0', '')
            if len(text) == length and all(text.count(str(d)) == key[d] for d in range(1, 10)):
                assert sum(map(int, str(coefficient))) == digit_sum
                actual = Counter(map(int, str(coefficient)))
                assert all(actual[d] == key[d] for d in range(1, 10))
                fixed.append(coefficient)
                print('Fixed point:', coefficient, 'nonzero digits:', length, flush=True)
    if length == args.limit:
        return
    for digit in range(first, 10):
        key[digit] += 1
        visit(digit, length + 1, digit_sum + digit, coefficient * binomials[digit_sum][digit])
        key[digit] -= 1


try:
    visit(1, 0, 0, 1)
    assert visited[1:] == [comb(k + 8, 8) for k in range(1, args.limit + 1)]
    print('Distinct multisets by nonzero-digit count:', visited[1:])
    print('Total checked:', sum(visited))
    print('Fixed points:', sorted(fixed))
    print('Stop reason: exhausted the requested nonzero-digit bound.')
finally:
    print(f'Elapsed seconds: {monotonic() - started:.3f}')
