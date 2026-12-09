# Lean verification of the fixed-weight comparison

For cutoff four and Hamming radii zero through six, the theorem compares every binary center with the center obtained by placing its ones first. It uses Wang’s original count of words with at most four **linear** adjacent changes. The proper-radius condition is $2d<n$. [Theorem in the original coordinates](../WangSorting/FormalRadii.lean)

## A reduction valid at every radius

The kernel checks that an arbitrary nonconstant center can be rotated to begin with a one and end with a zero. Its positive alternating run profile then has even length, and that length equals the number of circular changes. Rotation preserves the gap between the sorted and original counts at every even cutoff. [Profile and rotation](../WangSorting/RunReduction.lean) · [Change count](../WangSorting/RunMarks.lean)

At cutoff four a center with more than $4+2d$ circular changes contributes zero, since each flipped site changes at most two edges. For each remaining even run count $m$, extending a run of length at least
$$\max(1,d+2-m/2)$$
cannot decrease the gap. Shortening to that cap reduces the problem to finitely many profiles. If shortening reaches length $2d+1$, the gap is already zero because exactly one member of each complementary pair lies within radius $d$. These steps all use the original word counts. A sharper bound, $\max(1,d+1-m/2)$, follows from compressing sparse centers to an alternating word and bounding the sorted increment. The proof at radius six uses this sharper bound. [Sharpened reduction](../WangSorting/SharpCore.lean) [Run-dependent extension and reduction](../WangSorting/RunCore.lean)

## The exact finite check

The verified evaluator assigns one integer digit to each combination of change count and distance. For a length-$n$ word it uses base $2^{n+1}$, which exceeds the total number of candidates. An integer transfer product therefore packs every count without carries. The kernel proves that digit extraction recovers the desired count. It then checks each finite capped profile using integer arithmetic. [Packed count](../WangSorting/CoreCertificatePacking.lean) · [Certificates through radius five](../WangSorting/CoreCertificateStrictFive.lean) · [Radius-six certificate](../WangSorting/CoreCertificateSix.lean)

The finite witness sizes and the proof of dihedral pruning are detailed in the [certificate notes](kernel-core.md).

## A sufficient step for all radii

Lean verifies that a comparison for every proper singleton-to-double extension implies the comparison for every longer extension of that run. Reducing the surviving profiles to all unit lengths leaves only alternating lengths $2d+2$ and $2d+4$. This is a conditional reduction. The two alternating cases now have a uniform Lean proof. The singleton-to-double inequality in its full generality remains open. [Alternating theorem](alternating-transfer.md) · [Single-hypothesis reduction](../WangSorting/AllRadiiBridge.lean)

The kernel also checks a failure of a different approach. A reflection at length 14 reduces the center’s circular changes from six to four, yet its admissible radius-six count falls from 910 to 907. [Exact reflection witness](../WangSorting/ReflectionWitness.lean)
