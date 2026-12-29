# Pretty good state transfer on odd paths with transcendental end weights

**Theorem.** Let $A$ be the adjacency matrix of a path on $2m+1$ vertices, $m\ge1$, with both end edges weighted by the same real transcendental number $a$ and all other edges weighted by $1$. For every $\varepsilon>0$ some $t>0$ satisfies
$$
|(e^{-itA})_{2m,0}|>1-\varepsilon.
$$

This note describes the argument checked in [OddChain.lean](OddChain.lean) for [Question 1 in Section 4 of arXiv:2609.16549v1](https://arxiv.org/html/2609.16549v1#S4). [Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P001382/v/1/) gives a more general theorem via a formal power series argument and Galois conjugation. The proof here uses the recurrence for unit interior edges. The valuation may be chosen separately for each eigenvalue under consideration.

## Reflection and recurrence

Write $s=a^2$ and $d=(-1)^m$. All off-diagonal entries immediately above the diagonal are nonzero, so a single first coordinate determines an eigenvector by recurrence. Reflection commutes with $A$ and squares to the identity. Each eigenvector therefore has a reflection sign $\sigma=\pm1$.

For eigenvalue $x$, multiply just the two endpoint coordinates by $a$ to obtain a sequence $b$. It satisfies
$$
b_0\ne0,\quad s b_1=x b_0,\quad b_{j+2}=x b_{j+1}-b_j,\quad b_{2m-j}=\sigma b_j.
$$
At $x=0$ this forces $\sigma=d$. Otherwise $x b_m=(1+\sigma)b_{m-1}$, so $b_{m-1}\ne0$ since two consecutive zeros are impossible. Normalize $b_{m-1}=1$. If $x$ were algebraic, then $b_m$ would be algebraic. Backward recurrence would make $s=x b_0/b_1$ algebraic, a contradiction.

Choose $u$ with $xu=u^2+1$ and put $y=u^2$. Thus $u\ne0$. Iteration gives $u b_{i+1}-b_i=u^i(u b_1-b_0)$. Taking $i=2m-1$ and using reflection gives
$$
xu(y^m+\sigma)=s(y^m+\sigma y). \tag{1}
$$

## Isolating one pair

Fix an eigenvalue $\theta$ of sign $-d$. It is nonzero and transcendental. With $K$ the algebraic numbers inside $\mathbb C$, evaluate $X$ at $\theta$ to embed $K[X]_{(X)}$ in $\mathbb C$. A valuation ring of $\mathbb C$ dominating this local ring gives a multiplicative non-Archimedean valuation $v$ trivial on $K^\times$ with $0<v(\theta)<1$. Write $z\equiv w$ when $v(z-w)<1$.

Whenever $v(x)<1$, the quadratic equation forces $v(u)=1$ and $y\equiv-1$. For $\theta$, equation (1) reads
$$
(y+1)(y^m-d)=s(y^m-dy). \tag{2}
$$
Set $G_m(z,w)=\sum_{i=0}^{m-1} z^i w^{m-1-i}$. The left side equals $\theta^2 yG_m(y,-1)$. The factors $yG_m(y,-1)$ and $y^m-dy$ reduce to $md$ and $2d$, both units. Hence $v(s)=v(\theta)^2$.

We claim that every mode outside the sign $-d$ pair $\pm\theta$ has an algebraic constant $C_x$ with $v(x-C_x)\le v(s)$.

* If $v(x)\ge1$, choose $u$ or its inverse so $v(u)\le1$. A strict inequality would make the left side of (1) a unit and the right side small. Thus $v(u)=1$, $v(x)=1$ and $v(u^{2m}+\sigma)\le v(s)$. Factoring gives a root $\zeta$ of $Z^{2m}+\sigma$ with $u\equiv\zeta$. Since $G_{2m}(u,\zeta)$ reduces to the unit $2m\zeta^{2m-1}$, we have $v(u-\zeta)\le v(s)$. Take $C_x=\zeta+\zeta^{-1}$.
* If $v(x)<1$ and $\sigma=d$, the factor $y^m+d$ in (1) is a unit. Take $C_x=0$.
* If $v(x)<1$ and $\sigma=-d$, let $b$ be the value of $y$ for $\theta$ and $c=b^{-1}$. Both solve (2) and reduce to $-1$. They are distinct since $b=1$ has the wrong residue and $b=-1$ forces $\theta=0$. A third solution $y\equiv-1$ would give, by subtracting (2) at $b$ and $c$ separately from (2) at $y$, dividing by the respective differences and subtracting again,
$$
(y+1-s)(G_m(y,b)-G_m(y,c))=-(b^m-c^m).
$$
The left side has value strictly below $v(b-c)$ by polynomial divisibility and $v(y+1-s)<1$. The right side has value $v(b-c)$ since $G_m(b,c)$ is a unit. Thus $y=b$ or $c$, and $x^2=y+2+y^{-1}=\theta^2$.

In any integer relation $\sum_j k_j x_j=0$, collect the chosen pair as $N\theta$. The remaining terms sum to $C+e$ with $C$ algebraic and $v(e)<v(\theta)$. First $C=0$ since otherwise its value is 1. Then $N=0$ since every nonzero integer has value 1. The coefficients on this pair therefore sum to an even number. Repeating for each pair gives $\prod_j(d\sigma_j)^{k_j}=1$.

## Simultaneous approximation and transfer

Put $q_j=d\sigma_j$ and $F(t)_j=e^{itx_j}$. The compatibility just proved places $q$ in the closure $H$ of this flow. Indeed, otherwise the compact sets $H$ and $qH$ are disjoint. Separate them by a continuous function taking values 0 and 1 respectively. Approximate it uniformly within $1/3$ by a trigonometric polynomial $p$ using Stone–Weierstrass. Then $p(qF(t))-p(F(t))$ has strictly positive real part everywhere. Its zero-frequency terms vanish by compatibility. For each remaining frequency $\omega$, the operation $f(t)\mapsto f(t)+f(t+\pi/\omega)$ kills that frequency while preserving strictly positive real part. Applying all these commuting operations gives a contradiction.

In an orthonormal eigenbasis the target phases implement $d$ times reflection. By continuity the endpoint amplitude can approach modulus 1. Since $q=q^{-1}$ we can approximate with either time orientation, taking the time positive for $e^{-itA}$. Using tolerance $\min(\varepsilon,1)$ excludes time zero because the two endpoints are distinct.
