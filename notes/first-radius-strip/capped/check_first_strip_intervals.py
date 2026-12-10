#!/usr/bin/env python3
"""Bound the exact first-strip subset sum over boxes of clipped run lengths."""

from collections import Counter
from itertools import combinations
from math import comb
import sys

from check_quartet_five_layers import normalized_trace


def subset_terms(p):
    runs = tuple(range(2 * p))
    sorted_order = runs[::2] + runs[1::2]
    for size in range(p - 3, p + 1):
        for selected in combinations(runs[1:], size):
            subset = frozenset(selected)
            numerator = Counter(normalized_trace(sorted_order, subset))
            numerator.subtract(normalized_trace(runs, subset))
            values = [
                sum(numerator[j] * comb(residual - j + 3, 3)
                    for j in range(1, residual + 1))
                for residual in range(p + 2 - size)
            ]
            if any(values):
                mask = sum(1 << i for i in subset)
                minima = [
                    [min(values[lo:hi + 1]) for hi in range(lo, len(values))]
                    for lo in range(len(values))
                ]
                yield mask, size, minima


def certify(p, nonunits):
    terms = tuple(subset_terms(p))
    radius = p + 1
    reserve = p * (2 * p * p + 1) // 3
    placements = boxes = divisions = 0
    minimum = None
    for locations in combinations(range(1, 2 * p), nonunits):
        locations_mask = sum(1 << i for i in locations)
        active = []
        for mask, size, minima in terms:
            varying = mask & locations_mask
            count = bin(varying).count("1")
            if size + count < radius:
                active.append((varying, size + count, size + 4 * count, minima))

        def visit(remaining, current):
            nonlocal boxes, divisions, minimum
            bound = reserve + sum(
                minima[max(0, radius - high)][radius - low - max(0, radius - high)]
                for _, low, high, minima in current
            )
            if bound > 0:
                boxes += 1
                minimum = bound if minimum is None else min(minimum, bound)
                return
            if not remaining:
                raise AssertionError((p, locations, bound))
            # Split the unknown coordinate present in the most active terms.
            position = max(remaining, key=lambda i: sum(int(mask >> i & 1)
                                                       for mask, _, _, _ in current))
            bit = 1 << position
            tail = tuple(i for i in remaining if i != position)
            here = [(mask ^ bit, low, high, minima)
                    for mask, low, high, minima in current if mask & bit]
            there = [term for term in current if not term[0] & bit]
            divisions += 1
            for length in range(2, 6):
                visit(tail, there + [(mask, low + length - 2, high - (5 - length), minima)
                                   for mask, low, high, minima in here
                                   if low + length - 2 < radius])

        visit(locations, active)
        placements += 1
    return placements, boxes, divisions, minimum


if __name__ == "__main__":
    p, nonunits = map(int, sys.argv[1:]) if len(sys.argv) > 1 else (7, 7)
    assert p >= 4 and 3 <= nonunits < 2 * p
    placements, boxes, divisions, minimum = certify(p, nonunits)
    print(f"p={p} nonunits={nonunits} placements={placements} "
          f"positive_boxes={boxes} splits={divisions} min_bound={minimum}")
