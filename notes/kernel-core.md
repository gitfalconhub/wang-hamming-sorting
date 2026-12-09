# Formal finite certificates for cutoff four

The finite tables compare Wang's original word counts after grouping all ones together. Every table is verified by the Lean kernel with exact natural-number arithmetic. The transfer interpretation, Hamming cutoff, cyclic symmetry, finite search and link to the original finite-coordinate words are all included in the proof.

## Counting words with one integer

For a length-n center and even cutoff k, choose a digit base B = 2^(n+1) and row width w = n+k+1. Encode each candidate with cyclic change count j and distance r as B^(j+wr). Multiplying the binary transfer matrices at change weight B and mismatch weight B^w adds one such unit for each candidate word. A digit cannot carry into the next position because only 2^n candidates exist. Change counts are at most n, so the exponents distinguish every change count and Hamming distance. Summing the digits with j ≤ k and r ≤ d gives the original volume, at every nonempty length and every radius. The compiled theorem is [CoreCertificate.volume_eq](../WangSorting/CoreCertificatePacking.lean).

The checker enumerates all positive ordered run lengths up to the specified cap. Its soundness theorem translates a Boolean result directly into a nonnegative sorted-minus-original gap. On the larger tables it skips profiles with a strictly smaller rotated or reflected code. These operations preserve the gap. Strict descent ensures each nonminimal profile is covered by a tested one. Distinct starting bits are handled by the original complement symmetry. [Table adapter](../WangSorting/CoreCertificate.lean) · [Dihedral proof](../WangSorting/CoreCertificateDihedral.lean)

## Certificates

The strict cap is max(1,d+2−m/2) and the sharp cap is max(1,d+1−m/2) for m positive even runs. The table includes every positive even m through 4+2d. Each theorem assumes that the sum of the run lengths exceeds 2d.

| Radius | Run-length cap | Lean theorem |
| ---: | --- | --- |
| 3 | Strict | [CoreCertificate.strict_three](../WangSorting/CoreCertificateStrict.lean) |
| 4 | Strict | [CoreCertificate.strict_four](../WangSorting/CoreCertificateStrict.lean) |
| 5 | Strict | [CoreCertificate.strict_five](../WangSorting/CoreCertificateStrictFive.lean) |
| 6 | Sharp | [CoreCertificate.sharp_six](../WangSorting/CoreCertificateSix.lean) |

At radius six the run counts are 2, 4, 6, 8, 10, 12, 14 and 16. Their caps are 6, 5, 4, 3, 2, 1, 1 and 1. This covers 12,345 ordered profiles before filtering for proper radius. The three larger profile spaces, with 4,096, 6,561 and 1,024 ordered inputs, compile in separate modules. [Six runs](../WangSorting/CoreCertificateSix6.lean) · [Eight runs](../WangSorting/CoreCertificateSix8.lean) · [Ten runs](../WangSorting/CoreCertificateSix10.lean)

The passage from these bounded length certificates to arbitrary lengths also requires the relevant run-extension theorem. The standalone table statements expose their exact conditions. The kernel checks use neither native decision procedures nor external finite enumerations.
