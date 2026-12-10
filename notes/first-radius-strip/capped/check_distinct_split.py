#!/usr/bin/env python3
"""Replay the four-distinct-run splitting with literal two-change words."""

from functools import cache
from itertools import accumulate
from random import Random

from check_quartet_obstructions import grouped_quartets, slope
from check_neutral_growth import candidates


@cache
def erased_gap(profile, omitted):
    """Keep original colors when erasing a block, even at a merged seam."""
    center = 0
    size = 0
    for index, length in enumerate(profile):
        if index == omitted:
            continue
        if index % 2 == 0:
            center |= ((1 << length) - 1) << size
        size += length
    ordered = (1 << center.bit_count()) - 1
    counts = [0] * (size + 1)
    for word in candidates(size, 2):
        counts[(word ^ ordered).bit_count()] += 1
        counts[(word ^ center).bit_count()] -= 1
    return tuple(accumulate(counts))


def at(gap, radius):
    return gap[radius] if 0 <= radius < len(gap) else 0


def check(profile, radius):
    grown = (2, *profile[1:])
    ordinary_two = at(erased_gap(grown, -1), radius) - at(erased_gap(profile, -1), radius)
    assert ordinary_two >= 0
    marked_scalar = at(erased_gap(profile, 0), radius - 1)
    assert marked_scalar >= 0
    peers = 0
    for index, length in enumerate(profile):
        if index == 0 or length == 1:
            continue
        old_gap = erased_gap(profile, index)
        new_gap = erased_gap(grown, index)
        gain = sum(at(new_gap, radius - i) - at(old_gap, radius - i)
                   for i in range(1, length))
        assert gain >= 0
        peers += gain
    distinct = sum(grouped_quartets(profile, radius).values())
    assert slope(profile, radius) == distinct + ordinary_two + marked_scalar + peers, (profile, radius)


def main():
    rng = Random(491521)
    checks = 0
    for m in (8, 10, 12):
        for _ in range(35):
            profile = (1, *(rng.randrange(1, 5) for _ in range(m - 1)))
            for radius in range(max(m // 2 + 1, *profile), (sum(profile) + 1) // 2):
                check(profile, radius)
                checks += 1
    print(f"Replayed {checks:,} proper capped slopes, each using literal cutoff-two windows.")


if __name__ == "__main__":
    main()
