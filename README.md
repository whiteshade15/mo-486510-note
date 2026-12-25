# The sign of a weighted sum of Gaussian-binomial coefficients (MathOverflow question 486510)

*Cyrus White (whiteshade15), December 2026.*

> **AI assistance.** The proof below was found and written with the help of an AI system (Claude, Anthropic). I have read it and checked it, and the numerical checks were run by computer. Errors are mine to correct; comments are welcome.

## 1. The question

For integers $s \ge 0$, $n \ge 0$, $m \ge 0$, let $\eta(s,n,m)$ be the number of partitions of $s$ into at most $n$ parts, each part at most $m$. Equivalently,

$$\sum_{s \ge 0} \eta(s,n,m)\, q^s = \binom{n+m}{n}_q .$$

[MathOverflow question 486510](https://mathoverflow.net/questions/486510) (posted in January 2025, unanswered as of December 2026) considers

$$D = \sum_{s_L + s_R = s - u_c} (s_L - s_R)\, \eta(s_L, n_L, u_c)\, \eta(s_R, n_R, u_c),$$

for integers with $0 < u_c < s$ and $0 < n_L, n_R \le s - u_c$, and asks whether

$$\operatorname{sgn} D = \operatorname{sgn}(n_L - n_R).$$

Throughout, write

$$m = u_c \ge 1,\qquad N = s - u_c \ge 1,\qquad L = n_L,\qquad R = n_R,\qquad \eta_n(a) = \eta(a, n, m).$$

## 2. Answer

**Theorem.** Let $m \ge 1$, $N \ge 0$ and $L > R \ge 1$. Then $D \ge 0$, and

$$D > 0 \iff R < N \le (L+R)\,m .$$

Since exchanging $L$ and $R$ changes the sign of $D$, and $D = 0$ when $L = R$, this settles the question:

1. **As literally stated, the answer is no.** If $N > (L+R)m$, no pair of partitions fits in the two boxes, the sum is empty and $D = 0$, while $\operatorname{sgn}(n_L - n_R) \ne 0$ when $n_L \ne n_R$. The smallest example is $s = 5$, $u_c = 1$, $n_L = 1$, $n_R = 2$: here $N = 4$, but $s_L \le 1$ and $s_R \le 2$, so $D = 0$ while $\operatorname{sgn}(n_L - n_R) = -1$. This refutation of the literal statement is already recorded on Left to Solve: the formal (Lean) disproof of the catalogue's version, by **jaredwilder** (PR #38199, accepted 28 November 2026), uses a counterexample of the same kind. Credit for it goes to them.
2. **With the natural restriction $s - u_c \le (n_L + n_R)\,u_c$** (that is, when the sum defining $D$ is not empty), **the answer is yes.** In the range of the question, $\max(n_L, n_R) \le N$; so if $n_L \ne n_R$, then $N > \min(n_L, n_R)$, and the theorem gives $\operatorname{sgn} D = \operatorname{sgn}(n_L - n_R)$.

## 3. Proof

### Step 1: rewriting with multisets

A partition with at most $L$ parts, each at most $m$, is the same thing as a multiset of exactly $L$ values in $\{0, 1, \dots, m\}$ (pad with zeros). So a pair $(\lambda, \mu)$, with $\lambda$ in the $L \times m$ box, $\mu$ in the $R \times m$ box and $|\lambda| + |\mu| = N$, is the same thing as a pair $(C, \rho)$ where

- $C = \lambda \uplus \mu$ is a multiset of $L + R$ values in $\{0, \dots, m\}$ with sum $N$, and
- $\rho = \mu$ is a sub-multiset of $C$ of size $R$ (and then $\lambda = C \setminus \rho$).

Conversely, every such $(C, \rho)$ gives a valid pair. Let the distinct values of $C$ be $v_1 < \dots < v_k$, with multiplicities $c_1, \dots, c_k$, so $\sum_i c_i = L + R$. A sub-multiset $\rho$ of size $R$ is a vector $r = (r_1, \dots, r_k)$ with $0 \le r_i \le c_i$ and $\sum_i r_i = R$, and

$$|\lambda| - |\mu| = \sum_i (c_i - r_i)\, v_i - \sum_i r_i\, v_i = \sum_i (c_i - 2 r_i)\, v_i .$$

Since $D = \sum_{(\lambda,\mu)} (|\lambda| - |\mu|)$, we get

$$D = \sum_C D_C, \qquad D_C = \sum_i v_i \sum_{r \in S_R(c)} (c_i - 2 r_i),$$

where, for $T = \sum_i c_i$ and $0 \le t \le T$,

$$S_t(c) = \Big\{ r \in \mathbb{Z}^k : 0 \le r_i \le c_i,\ \sum_i r_i = t \Big\}$$

is a slice of the box $\prod_i [0, c_i]$.

### Step 2: a lemma on slices of a box

**Lemma.** Fix $c$ and $T = \sum_i c_i$.

(a) The map $r \mapsto c - r$ is a bijection from $S_t$ onto $S_{T-t}$.

(b) For each $i$, the average $A_i(t)$ of $r_i$ over $S_t$ is nondecreasing in $t$.

*Proof.* (a) is clear. For (b), pick $r$ uniformly in $S_t$. Then

$$\Pr_t(r_i = x) \;\propto\; \mathbf{1}[0 \le x \le c_i]\; w(t - x),$$

where $w(u)$ is the number of ways to choose the other coordinates with sum $u$, i.e. the coefficient of $q^u$ in $\prod_{j \ne i} (1 + q + \dots + q^{c_j})$. Each factor has a log-concave coefficient sequence with no internal zeros, and products preserve this (a classical fact; see R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*, 1989). So $w$ is log-concave with no internal zeros, and its support is an interval.

Hence the ratio $w(t+1-x)/w(t-x)$ is nondecreasing in $x$ wherever both terms are positive, and the support of $r_i$ under $S_{t+1}$ is the support under $S_t$ shifted by at most one step to the right at each end. These two facts give the monotone likelihood ratio property, so the law of $r_i$ on $S_{t+1}$ stochastically dominates its law on $S_t$, and $A_i(t+1) \ge A_i(t)$. (This is the discrete case of Efron's monotonicity theorem, B. Efron, *Ann. Math. Statist.* 36 (1965).) $\square$

### Step 3: $D \ge 0$

Fix $C$ and put $T = L + R$, $K = |S_R| = |S_L|$ (equal by (a), since $L = T - R$; and $K \ge 1$). By (a),

$$\sum_{r \in S_R} r_i = \sum_{r' \in S_L} (c_i - r'_i) = K c_i - \sum_{r' \in S_L} r'_i .$$

Therefore

$$\sum_{r \in S_R} (c_i - 2 r_i) = \sum_{r' \in S_L} r'_i - \sum_{r \in S_R} r_i = K\,\big(A_i(L) - A_i(R)\big) \ge 0$$

by (b), because $L > R$. As every $v_i \ge 0$, each $D_C \ge 0$, so $D \ge 0$.

### Step 4: when is $D = 0$?

- **$N > (L+R)m$.** There is no pair $(\lambda, \mu)$, so $D = 0$.
- **$N \le R$.** For $0 \le a \le N$, a partition of $a$ has at most $a \le R < L$ parts, so $\eta_L(a) = \eta_R(a)$ there. Then
  $$D = \sum_{a=0}^{N} (2a - N)\, \eta_L(a)\, \eta_L(N - a) = 0,$$
  because the substitution $a \mapsto N - a$ changes the sign of each term.
- **$R < N \le (L+R)m$.** It suffices to find one multiset $C$ with $D_C > 0$. Write $N = (L+R)k + j$ with $0 \le j < L + R$. Then $k \le m$, and $k = m$ forces $j = 0$, so all values below lie in $\{0, \dots, m\}$. Take
  $$C = \{(k+1)^{j},\ k^{L+R-j}\}.$$
  If $x$ is the number of copies of $k+1$ in $\rho$, then $x$ runs once over each integer of the interval $[a, b]$ with $a = \max(0, j - L)$, $b = \min(j, R)$, and
  $$|\lambda| - |\mu| = N - 2(Rk + x) = (L - R)k + j - 2x .$$
  So $D_C = (b - a + 1)\big((L-R)k + j - (a + b)\big)$, and the last factor is positive in every case:
  - if $k \ge 1$: for $j \le R$ it equals $(L-R)k$; for $R < j \le L$ it equals $(L-R)k + j - R$; for $j > L$ it equals $(L-R)k + L - R$;
  - if $k = 0$ (so $N = j$ and $R < N < L + R$): for $N \le L$ it equals $N - R$; for $N > L$ it equals $L - R$.

  Hence $D \ge D_C > 0$. $\blacksquare$

## 4. Remarks

- **Why the obvious approach fails.** One may try to show directly that $\eta_L(a)/\eta_R(a)$ is nondecreasing in $a$ (a likelihood-ratio argument on the two Gaussian coefficients). This is false in general: for $m = 3$ the ratio $\eta_4(a)/\eta_3(a)$ is not monotone around $a = 8, 9$. This matches the "rare counterexamples" noted in the question for the pairing argument. The multiset rewriting avoids the problem: it compares slices of one box rather than two different boxes.
- **A stronger statement seems true.** Numerically, for every threshold $t$, the number of pairs with $|\lambda| \ge t$ is at least the number with $|\mu| \ge t$ (checked in 593,100 cases). We have not proved it, and it is not needed here.
- **Numerical checks.** The table of the question ($s = 10$, $u_c = 3$) is reproduced exactly. For all $s \le 25$ and all admissible $u_c, n_L, n_R$ (32,500 cases), $\operatorname{sgn} D$ equals $\operatorname{sgn}(n_L - n_R)$ when $s - u_c \le (n_L + n_R) u_c$, and $D = 0$ otherwise, with no exception. A brute force over pairs $(\lambda, \mu)$ confirms $D_C \ge 0$ for every multiset $C$ in a smaller range.

*Cyrus White (whiteshade15)*
