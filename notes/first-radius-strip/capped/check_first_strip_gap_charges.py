#!/usr/bin/env python3
"""Verify the small local gap bounds and the three remaining run counts."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb

from replay_quartet_first_strip_marked import parts


ONE = (1, 0, 0, 0)
ZERO = (0, 0, 0, 0)
GEOMETRIC = (1, 1, 1, 1)


def add(left, right, sign=1):
    return tuple(x + sign * y for x, y in zip(left, right))


def multiply(left, right):
    return tuple(sum(left[j] * right[i-j] for j in range(i+1)) for i in range(4))


def shift(poly, amount):
    return tuple(poly[i-amount] if i >= amount else 0 for i in range(4))


def multiply_all(polys):
    result = ONE
    for poly in polys:
        result = multiply(result, poly)
    return result


def offsets(length):
    return tuple(int(i < length) for i in range(4))


@cache
def offsets_product(lengths):
    return multiply_all(map(offsets, lengths))


@cache
def gap(lengths):
    """For slack s >= 0, the s+1 interior sites form one gap factor."""
    result = ZERO
    for index in range(len(lengths)):
        remaining = lengths[:index] + lengths[index+1:]
        result = add(result, shift(offsets_product(remaining), index))
    return result


def marked_part(right, left, shell):
    """Both marked-gap sizes are encoded by their tuples of interior lengths."""
    right_gap, left_gap = gap(right), gap(left)
    if shell:
        from_right = ZERO
        from_left = ZERO
        if len(right) > 1:
            from_right = shift(multiply_all((gap(right[1:]), left_gap, GEOMETRIC)), right[0])
        if len(left) > 1:
            from_left = shift(multiply_all((gap(left[:-1]), right_gap, GEOMETRIC)), left[-1] + 1)
        return add(add(from_right, from_left), multiply(right_gap, left_gap), -1)
    from_right = multiply_all((offsets_product(right), left_gap, GEOMETRIC))
    from_left = multiply_all((offsets_product(left), right_gap, GEOMETRIC))
    return add(from_right, shift(from_left, len(left) + 1))


@cache
def gap_options(slack):
    return tuple(set(gap(lengths) for lengths in product(range(1, 5), repeat=slack+1)))


@cache
def envelope(right_slack, left_slack, rest, shell):
    """Upper bounds for every coefficient up to each residual degree."""
    right_lengths = tuple(product(range(1, 5), repeat=right_slack+1))
    left_lengths = tuple(product(range(1, 5), repeat=left_slack+1))
    other = {multiply_all(polys) for polys in product(*map(gap_options, rest))}
    bound = ZERO
    for right, left in product(right_lengths, left_lengths):
        mark = marked_part(right, left, shell)
        for poly in other:
            bound = tuple(max(a, b) for a, b in zip(bound, multiply(mark, poly)))
    return tuple(max(bound[:i+1]) for i in range(4))


def compositions(total, slots):
    if slots == 1:
        yield (total,)
    else:
        for head in range(total + 1):
            for tail in compositions(total - head, slots - 1):
                yield (head,) + tail


def support_mask(slacks):
    # Peers at sites 1,...,2p-1 take bits 0,...,2p-2; site zero is fixed.
    pos = mask = 0
    for slack in slacks[:-1]:
        pos += 2 + slack
        mask |= 1 << (pos - 1)
    return mask


def check_gap_envelopes():
    # Four unmarked slots suffice to describe every partition of four.
    # The indexed slots give the leading two terms by the binomial basis
    # when the actual number of unmarked slots is x=p-4.
    counts = []
    for x in range(5):
        count = 0
        for right, *rest, left in compositions(4, x+2):
            if not right and not left:
                continue
            pieces = tuple(sorted(s for s in rest if s))
            if right + left == 1 and pieces == (1, 1, 1):
                continue
            table = envelope(right, left, pieces, True)
            assert table[:2] == (0, 0)
            count += table[3]
        assert count == 29 + 36*x + 19*comb(x, 2)
        counts.append(count)

    def independent_allowance(p):
        single_long = envelope(2, 0, (), False)[2] + envelope(0, 2, (), False)[2]
        two_marked = envelope(1, 1, (), False)[2]
        one_marked = envelope(1, 0, (1,), False)[2] + envelope(0, 1, (1,), False)[2]
        return single_long + two_marked + (p-3) * one_marked

    assert [independent_allowance(p) for p in (14, 15)] == [414, 448]
    return counts


def terms(p):
    for shell, extra, degree in ((False, 2, 2), (True, 4, 3)):
        for right, *rest, left in compositions(extra, p-extra//2):
            pieces = tuple(sorted(s for s in rest if s))
            if shell:
                if not right and not left:
                    continue
                if right + left == 1 and pieces == (1, 1, 1):
                    continue
            values = envelope(right, left, pieces, shell)
            if values[degree]:
                yield support_mask((right, *rest, left)), values[:degree+1][::-1]


def certify_run_count(p):
    active = tuple(terms(p))
    lower = p*(2*p*p+1)//3 - 2*p - comb(p-1, 2)
    nodes = Counter()
    splits = Counter()
    minimum = lower
    n = 2*p - 1

    def visit(missing, next_site, left):
        nonlocal minimum
        nodes[7-left] += 1
        upper = 0
        for support, budgets in active:
            present = bin(support & missing).count("1")
            if present < len(budgets):
                upper += budgets[present]
        if upper < lower:
            minimum = min(minimum, lower - upper)
            return
        assert left > 0, (p, missing, upper, lower)
        splits[7-left] += 1
        for bit in range(next_site, n-left+1):
            visit(missing | (1 << bit), bit+1, left-1)

    visit(0, 0, 7)
    return len(active), tuple(nodes.values()), tuple(splits.values()), minimum


def check_literal(profile):
    """Compare exact gap polynomials with literal four-switch counts."""
    m = len(profile)
    p = m // 2
    radius = p + 1
    _, separate, adjacent, shells = parts(profile, tuple(range(m)), radius, True)
    for is_shell, extra in ((False, 2), (True, 4)):
        for slacks in compositions(extra, p-extra//2):
            starts = [0]
            for s in slacks[:-1]:
                starts.append(starts[-1] + 2 + s)
            support = frozenset(starts)
            residual = radius - sum(profile[i] for i in support)
            if residual < 0:
                continue
            sites = [profile[start+1:start+s+2] for start, s in zip(starts, slacks)]
            local = multiply_all(gap(levels) for levels in sites[1:-1])
            degree = multiply(local, marked_part(sites[0], sites[-1], is_shell))
            expected = (adjacent[support, 1] + adjacent[support, m-1] - shells[support]
                        if is_shell else separate[support])
            assert degree[residual] == expected, (profile, slacks, degree[residual], expected)


def main():
    print("Local gap margins verified:", check_gap_envelopes())
    for p in range(11, 14):
        print(f"Half-run count {p}, term count, nodes, splits, minimum gap: {certify_run_count(p)}")
    from random import Random

    random = Random(491521)
    for p in range(4, 13):
        for excess in (3, 5, 9, 12):
            profile = [1] * (2*p)
            for _ in range(excess):
                peer = random.randrange(1, 2*p)
                profile[peer] += 1
            check_literal(tuple(profile))
    print("Literal four-switch counts agree on 36 seeded profiles.")


if __name__ == "__main__":
    main()
