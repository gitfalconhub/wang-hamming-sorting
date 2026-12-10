# Symmetric coefficients of the two-state transfer recurrence

Let $F_0=0$, $F_1=1$, and $F_{m+2}=(1+y)F_{m+1}-y(1-t^2)F_m$.

For each $i$, write $L=m-1-2i$. When $L\ge0$, the coefficient of $t^{2i}$ in $F_m$ is
$$
y^i\sum_{j=0}^L\binom{i+j}{i}\binom{i+L-j}{i}y^j .
$$
For $L<0$ it is zero. This follows by expanding
$\sum_{m\ge1} F_m z^{m-1}=1/[(1-z)(1-yz)-yt^2z^2]$.
The displayed coefficients are symmetric and increase to the midpoint, by the ratio of consecutive binomial products. Their center, allowing zeros at the ends, is $(m-1)/2$ for every $i$. Products preserve symmetry and unimodality because a nonnegative symmetric unimodal sequence is a sum of uniform intervals with the same center, and the convolution of two intervals increases to their common midpoint after translation.
