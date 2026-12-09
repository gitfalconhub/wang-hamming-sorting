# Eliminating two coordinates from Wang’s volume

Write $V_k(y,d)$ for Wang’s original linear-jump count. For **every** cutoff $k\ge3$, every nonempty binary word $y$, and every integer $d\ge0$,
$$
V_k(y01,d+1)+V_{k-2}(y,d)+V_{k-3}(y,d)
= V_{k-1}(y00,d+1)+V_k(y,d)+V_{k-1}(y,d).
$$
This identity holds above and below half the length and for either parity of the cutoff.

Fix a candidate prefix $z$ and write $j$ for its number of jumps, $r$ for its distance from $y$, and $t$ for its last bit. For an ending $ab$, the jump count becomes $j+[t\ne a]+[a\ne b]$. Its extra distance from the two enlarged centers is as follows.

| Ending | Extra distance from $01$ | Extra distance from $00$ | Extra jumps |
| --- | ---: | ---: | --- |
| $00$ | 1 | 0 | $[t\ne0]$ |
| $01$ | 0 | 1 | $[t\ne0]+1$ |
| $10$ | 2 | 1 | $[t\ne1]+1$ |
| $11$ | 1 | 2 | $[t\ne1]$ |

At residual radius zero, the only eligible endings are $01$ for the first center and $00$ for the second. The extra jump for $01$ exactly matches the one-unit difference in cutoffs. At residual radius one or more, subtract the number of accepted endings near $00$ at cutoff $k-1$ from the number near $01$ at cutoff $k$. The table gives $0,1,2,1,0$ according as $j\le k-3$, $j=k-2$, $j=k-1$, $j=k$, or $j>k$, for either last bit. For negative residual radius neither ending qualifies. Multiplying the indicated difference by $[r\le d]$ and summing over $z$ proves the identity. [Lean proof in the original counts](../WangSorting/OddVolume.lean)

For cutoff four, put $y^*=1^u0^{n-u}$ where $u$ is the number of ones in $y$. Write $D_i(y,d)=V_i(y^*,d)-V_i(y,d)$. The word $y^*01$ is sorted up to cyclic rotation. Because the cutoff is even, rotation of a word and its center preserves admissibility and Hamming distance. Applying the identity to the two prefixes shows that the gap gained by reinserting a neighboring $01$ is
$$
 V_3(y^*00,d+1)-V_3(y00,d+1)+D_3(y,d)-D_2(y,d)-D_1(y,d).
$$
A uniform lower bound of zero on this expression would carry the cutoff-four sorting induction through every positive radius increase. It is a quantitative claim about how large the cutoff-three improvements are compared with the other two gaps. The identity alone leaves this claim open. [Original four-boundary formula](cutoff-four.md)

There is a direct interpretation of the last two subtracted counts at cutoff four. Among the cutoff-three neighbors of $y00$ at radius $d+1$, those whose last two bits differ have total count $V_2(y,d)+V_1(y,d)$. Indeed, the endings $01$ and $10$ both contribute one mismatch; one adds one jump to the prefix and the other adds two. Consequently, showing that sorting $y$ increases the count of those cutoff-three neighbors whose **last two bits agree** would settle the corresponding part of the induction. This is a single concrete comparison to investigate.

Other recent work also uses two-coordinate deletion. On December 9, 2026, lee-young-jik submitted a flat-pair reduction for Wang’s comparison to a constant center and a proof of its boundary cases. The author identifies two remaining deletion inequalities. The recurrence above compares the two specific endings $01$ and $00$ and applies to either parity of $k$. We make no claim about historical priority. [Flat-pair reduction](https://github.com/lefttosolve2/open-math-agents/pull/232488) · [Anchored cutoff-two shell estimate](https://github.com/lefttosolve2/open-math-agents/pull/227619)
