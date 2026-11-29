# Brownian search with renewal resetting

[Research note (PDF)](paper/renewal-search.pdf) · [LaTeX source](paper/renewal-search.tex) · [Numerical checks](paper/check_search.py)

A one-dimensional Brownian searcher with diffusivity $D$ returns to its origin at independent renewal times. The target distance is drawn once from density $p$ and stays fixed throughout the search. With $f(x)$ the probability of hitting the target in one excursion, the target-averaged mean search time has lower bound

$$
B_p=\frac1D\int_0^\infty\left(\int_z^\infty\sqrt{p(x)}\,dx\right)^2 dz.
$$

The note compares its global optimality statement with [Evans and Ray's variational calculation](https://arxiv.org/abs/2410.01941).

## Verified in Lean 4

| Source | Theorems and scope |
|---|---|
| [Green.lean](Green.lean) | For any strictly positive symmetric measurable kernel, prove the exact nonnegative remainder in extended nonnegative reals. For finite lower bound, equality is equivalent to the square root of the target density being almost everywhere proportional to the hit profile. |
| [Poisson.lean](Poisson.lean) | Derive the fixed-duration Green integral from the half-line Poisson equation and its boundary data. |
| [Renewal.lean](Renewal.lean) | Sum the geometric series of excursion costs, mix the deterministic Green kernel over a probability law, and prove the square-tail lower bound for the resulting renewal objective. |
| [BrownianSearch.lean](BrownianSearch.lean) | Factor the minimum kernel by Tonelli, specialize the lower bound to positive distances, and prove global optimality of the Lomax hit profile against every positive measurable competitor. |
| [Lomax.lean](Lomax.lean) | Compute the gamma mixture of exponential hit profiles, the integrability threshold, and the minimum's value in dimensionless coordinates. |
| [Threshold.lean](Threshold.lean) | Prove that the dimensionless square-tail integral is infinite for every $\alpha\le 3/2$, including the endpoint, and evaluate it for $\alpha>3/2$. |
| [Identification.lean](Identification.lean) | Recover a positive clock law from the integer samples of its Laplace transform by polynomial approximation on the unit interval. |
| [GaussianClock.lean](GaussianClock.lean) | Construct the folded Gaussian endpoint law on the product of clock time and an independent standard normal. Its positive-distance tails uniquely determine the clock. |
| [OptimalClock.lean](OptimalClock.lean) | Combine finite equality and folded endpoint identification to prove uniqueness among clocks with continuous normalized hit profiles for a common nonzero target density. |

### 中文说明

证明直接对连续空间上的积分进行对称化。余项的被积函数为 $G(x,y)(h(x)f(y)-h(y)f(x))^2/(2f(x)f(y))$，其中 $h=\sqrt p$。它给出全局下界，余项在有限取等时消失，进而得到最优命中概率曲线的形状。Lomax 的显式比较定理为 `BrownianSearch.lomax_optimal`。

**形式化边界**　`clock_lower_bound` 明列重置时长的概率测度、命中概率以及确定时长的一轮成本所满足的 Green 恒等式。`green_of_poisson` 独立地从微分方程及边界条件推出该积分表示。布朗运动反射原理与热方程给出这些单轮输入的路径概率解释。从折叠高斯尾分布识别时钟律已通过 Lean 检查。`optimal_clock_unique` 明列命中曲线连续、在原点归一化、与折叠高斯尾概率相同的条件。把这些条件从布朗路径的反射原理推出，以及把一轮成本与热方程联系起来，仍由手稿中的纸笔论证给出。重尾目标的积分计算采用 $u=1+x/a$ 后的坐标，扩散系数与距离尺度保留在最终公式中。

## Reproduce the build

With Git and elan installed, run from the repository root. The toolchain and mathlib revision are pinned. The build treats warnings as errors and reports the axioms of the main results.

```sh
lake exe cache get Mathlib.MeasureTheory.Integral.Prod Mathlib.Analysis.SpecialFunctions.ImproperIntegrals Mathlib.Analysis.SpecialFunctions.Gamma.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.ContinuousMap.Weierstrass Mathlib.MeasureTheory.Measure.HasOuterApproxClosed Mathlib.Probability.Distributions.Gaussian
lake build
python paper/check_search.py
```

The Python script uses the standard library. Its numerical checks supplement the mathematical proofs.
