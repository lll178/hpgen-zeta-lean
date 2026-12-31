# Comparative appendix · Three arithmetic inputs and a common spectrum with multiplicity

Reviewed on 31 December 2026. [中文版](comparison.zh.md)

We compare HPGen with Minh-Tue Vo's prime Jacobi construction and Adam Henriksson's translation model from prime powers. All three distinguish the mass at a frequency from the dimension of the eigenspace. HPGen reconstructs a real-axis kernel of two variables from integer counts, reads integer layer counts from boundary projections of a graph closure, and verifies a regularized product on the whole plane for the compact inverse of the same multiplicity-preserving operator. Sections 2–4 below are mathematical comparisons on paper. They lie outside HPGen's Lean verification.

## 1. Prior work and the scope of the evidence

| Question | Vo, prime Jacobi | Henriksson, translations | HPGen |
|---|---|---|---|
| Input | Discrete samples and divided-difference moments from a von Mangoldt series and the logarithmic derivative of Gamma | An even function \(f\) built from a weighted prime-power sum and continuous corrections | The Laplace transform of an integer counting source and a Gamma factor, giving the same real-axis kernel as the completed function |
| Where the arithmetic result enters | A one-sided prime-sum window bound extracted from an upstream proof identifies the spectrum | The proved RH and an explicit formula give positivity of the translation kernel | An arithmetic bound from gln yields density of translates of the source, followed by positivity of the reflection Gram kernel |
| Multiplicity | Threshold subspaces of a Jacobi operator and the commutator average of a rank-one seed | Limiting projections of continuous cutoffs applied to averages of rank-one operators built from differences of translates | The marked spectral mass of a self-adjoint difference graph \(A\) in a reproducing kernel space gives the number of coordinate layers of \(B\) |
| Compact operators and outputs | \(K_V=(H_V^2+\tfrac14 I)^{-1}\), a signed operator \(H_V\), and compact resolvents | A generator \(H_H\) with multiplicity, a weighted translation trace, and finite Hermitian approximations | Square-summable diagonal entries of \(K=B^{-1}\) and a regularized product equal to the normalized \(\xi\) throughout the complex plane |

**Vo.** The [v3.0.0 release](https://github.com/minhtuev/hilbert-polya-lean/releases/tag/v3.0.0) is dated 27 December. We focus on its first construction. The [Jacobi operator](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/PrimeJacobi/CompactOperator.lean#L28-L61) uses moments and a capped continued fraction. At a positive ordinate \(\gamma\), the [node](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/DirectSpectrum/Levels.lean#L83-L91) is \(x_\gamma=(1+\gamma^2)^{-1}\), and the squared [seed coordinate](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/DirectSpectrum/Data.lean) is proportional to \(m_\gamma x_\gamma\), where \(m_\gamma\) denotes analytic multiplicity. For the Jacobi operator \(J\) and its averaged seed \(B_V\), [grade \(j\)](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/PrimeJacobi/CompactOperator.lean#L691-L752) excludes the positive eigendirections of \((j-\tfrac12)J-B_V\) when \(j\ge2\).

[RHBridge.window](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/Applied/RHBridge.lean#L882-L895) gives arbitrarily late intervals \([Y,Y^{3/2}]\) on which the upstream function `Deduction.G` is bounded above by \(x^{1/2+9\varepsilon}\), for each sufficiently small \(\varepsilon>0\). This function differs from `primeJacobiG` below. The proof [projected_estimate](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/Applied/PrimeEstimateFromRH.lean#L17-L22) supplies that estimate to [both_forms](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/DirectSpectrum/SignedTheorem.lean#L206-L224) in the applied theorem [both_from_projected](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/Applied/SignedApplied.lean#L12-L20). The imported estimate is an intermediate result of the RH development and itself suffices to [imply RH](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/DirectSpectrum/Levels.lean#L20-L40).

We checked Vo's statements and proof route in the public Lean sources. The signed theorem uses the [guarded predicate for nontrivial zeros](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/Analytic/WeilExplicitFormula.lean#L752-L762). The frozen compact challenge retains a `sorry`. A separate proof of the same type appears in [Solution.lean](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/Applied/Solution.lean). The [project guide](https://github.com/minhtuev/hilbert-polya-lean/tree/v3.1.1#1-prime-jacobi-operators) distinguishes the core checks, the applied layer using compiled imports, and determinant converses in Section 6 of the paper. The multiple-kernel checks of the core have a narrower scope than a full replay of all upstream dependencies.

**Henriksson.** The [28 December revision](https://hexagonmath.org/pdf/2612.10500v1#page=1), pp. 1–3, starts with the translation space \(\langle v_s,v_t\rangle=f(t-s)\). With \(h=1/b\), it averages the rank-one operators formed from \(\tfrac12v_{kh}+b(v_{(k+1)h}-v_{kh})\). Strong limits of continuous cutoffs preserve precisely the frequencies satisfying \(j\le m_\gamma\) in summand \(j\). The direct sum gives the operator with multiplicity. The [scope statement on p. 11](https://hexagonmath.org/pdf/2612.10500v1#page=11) describes the use of the community RH theorem and the first Riesz formula from Tau Ceti. It identifies the formalized results on positivity, self-adjointness, multiplicity and compact resolvent. The paper gives a separate Laplace calculation for (7), general mesh limits and some of the approximation estimates.

The [author's version page](https://hexagonmath.org/2612.10500v1) links [25721974](https://zenodo.org/records/25721974) as the Lean deposit and points to [25138062](https://zenodo.org/records/25138062) as a 12 December predecessor. The same bibliography identifies the latter under an Artin divisor title in reference [9]. Page 1 also credits [reference 6](https://doi.org/10.5281/zenodo.24960806), dated 8 December, with a layer construction using mass \(m_\gamma/\gamma^2\). Reference [15] concerns the [\(\xi\) determinant](https://doi.org/10.5281/zenodo.25441743). Our review covered the revision and the author's bibliography. The Zenodo payloads remain unchecked, so the predecessor date cannot establish the date of the later Lean archive. We did not independently rebuild either comparator.

**HPGen.** The local assembly record is dated 31 December. The [assembly](../lean/GlnAssembly.lean) takes `GaussianFoundations.Join.weilBound ℚ` through [GlnFacts](../lean/GlnFacts.lean) and [HPGenComplete](../lean/HPGenComplete.lean). The original `xiL` uses the completed function. The [arithmetic reconstruction](../lean/independent/Arithmetic.lean) identifies the same kernel from the integer source and Gamma, including the antidiagonal. Such exact infinite data retain the analytic information of the completed function. [Early](../lean/independent/Early.lean) shows that density of translates already suffices to locate the zeros before the counted operator enters. The closed theorem uses a proved arithmetic bound and has no outstanding RH argument. This comparison makes no claim that the different upstream bounds are logically equivalent.

## 2. Direct comparison of the arithmetic inputs

Write \(M(a)=\xi'(\tfrac12+a)/\xi(\tfrac12+a)\) and \(L(a,b)=(M(a)+M(b))/(a+b)\). A constant normalization of \(\xi\) has no effect on its logarithmic derivative. First take real \(a,b>\tfrac12\). Write \(G_V(a)\) for Vo's `primeJacobiG`. The prime series in its definition converges absolutely here. With \(s=\tfrac12+a\),
\[
 2aG_V(a)=\frac1s+\frac1{s-1}+
 \frac{\psi(s/2)-\log\pi}{2}-\sum_{n\ge2}\Lambda(n)n^{-s}=M(a),
 \qquad L(a,a)=2G_V(a).
\]
Here \(\psi=\Gamma'/\Gamma\). Vo's samples \(a_n=\sqrt{1-1/(n+2)}\) all lie in this range.

Let \(f\) be Henriksson's function (1), with \(f(0)=2+\gamma_E-\log(4\pi)\) and Euler constant \(\gamma_E\). Put \(F(a)=\int_0^\infty e^{-at}f(t)\,dt\). The [transform identity following (7), p. 3](https://hexagonmath.org/pdf/2612.10500v1#page=3) gives
\[
 M(a)=af(0)+(\tfrac14-a^2)F(a).
\]
Define the real signed measure \(\eta_a=\delta_0+(\tfrac12-a)e^{-at}\,dt\) on the nonnegative half-line. Then
\[
 \boxed{ L(a,b)=\iint f(t-u)\,d\eta_a(t)\,d\eta_b(u). }                  \tag{C1}
\]
Indeed \(f\) is even, with \(|f(t)|\ll (1+|t|^2)e^{|t|/2}\) from the prime expression. Splitting the double exponential integral at \(t=u\) gives \((F(a)+F(b))/(a+b)\). Adding the three terms involving the origin proves (C1). In this range the calculation uses arithmetic identities and absolute convergence without any input on positivity or zero locations.

**Positivity also transfers in reverse.** If every translation Gram matrix is positive semidefinite, truncation and approximation by discrete measures give positivity in (C1). Conversely suppose \(L\) is positive semidefinite on \((1/2,\infty)\). Since \(M(\tfrac12)=f(0)/2\) and \(M\) is regular there, \(F(a)\) has a finite limit at \(\tfrac12\) from the right. Taking this limit in the Gram entries of (C1) adjoins \(\delta_0\) to the family while preserving positivity. Linear combinations now give positivity on the exponential densities \(e^{-at}\). Taking \(a=2+n\), \(n\ge0\), their span is dense in \(L^1([0,\infty),e^t dt)\), since \(x=e^{-t}\) turns the norm of \(e^{-2t}p(e^{-t})\) into \(\int_0^1|p(x)|dx\). The growth bound above makes the integral form continuous in this norm. Approximate any finite family of point masses on the nonnegative half-line by averages on short intervals. Continuity of \(f\) and a common translation give positivity of all translation Gram matrices on the real line.

## 3. An explicit map between the single-layer operators

We now use the established real spectrum and multiplicities. Let \(\Gamma\) be the set of distinct signed ordinates and \(c_\gamma=m_\gamma/(\tfrac14+\gamma^2)\). Then \(0\notin\Gamma\) and \(\sum_\gamma c_\gamma<\infty\). Henriksson's (7) represents the first layer in \(\ell^2(\Gamma)\) by \(v_t(\gamma)=\sqrt{c_\gamma}e^{i\gamma t}\). These vectors span a dense subspace. For a vector orthogonal to them the resulting Fourier series converges absolutely, and the time average against each frequency recovers a coefficient.

For \(a\in\mathbb R\) set
\[
 V(a)_\gamma=\sqrt{c_\gamma}\frac{\tfrac12-i\gamma}{a-i\gamma}.
\]
For \(a>1/2\) this is exactly \(\int v_t\,d\eta_a(t)\). With the inner product linear in its second argument, for all real \(a,b\) we have
\[
 \langle V(a),V(b)\rangle
 =\sum_{\gamma\in\Gamma}\frac{m_\gamma}{(a+i\gamma)(b-i\gamma)}
 =L(a,b).                                                         \tag{C2}
\]
This follows by real analytic continuation from (C1). Alternatively pair opposite ordinates and use partial fractions with \(M(a)=\sum_{\gamma>0}2am_\gamma/(a^2+\gamma^2)\), extending to \(a+b=0\) by continuity. This also gives \(G_V(a)=\sum_{\gamma>0}m_\gamma/(a^2+\gamma^2)\) for \(a>1/2\).

Thus the map \(v(a)\mapsto V(a)\) on HPGen kernel vectors preserves inner products. If \(x\) is orthogonal to the image, continue \(\langle x,V(a)\rangle\) meromorphically in \(a\). Cauchy–Schwarz and \(\sum c_\gamma<\infty\) give locally uniform convergence away from the poles. The residue at every \(i\gamma\) vanishes, so \(x=0\). Hence the map extends to a unitary. The sign in [HPGenGraph](../lean/HPGenGraph.lean#L12-L20) gives
\[
 -i(aV(a)-bV(b))_\gamma=\gamma(V(a)-V(b))_\gamma .
\]
The right side is a square-summable sequence. The graph closure is contained in the maximal self-adjoint graph of multiplication by \(\gamma\). Self-adjointness of both operators gives equality. This identifies the **single layer** \(A\). The marked vector \(V(0)\) has mass \(m_\gamma/\gamma^2\), in agreement with [projection_mass](../lean/HPGenAtom.lean). After retaining \(m_\gamma\) coordinates, the **counted operator** \(B\) corresponds to Henriksson's full generator and to Vo's signed operator. A multiplicity space admits arbitrary unitary changes of basis, so there is no claim of a unique unitary in the counted model.

## 4. Normalizations of the compact operators, trace and determinants

Write \(K=B^{-1}\) and \(D(z)=\det_2(I-zK)\) with the diagonal product of HPGen's [ExactInverse](../lean/HPGenPencil.lean#L80-L89). Transporting the two compact operators to the same space gives
\[
 T=K^2(I+K^2/4)^{-1}=(B^2+\tfrac14 I)^{-1}.
\]
This trace-class operator represents Vo's \(K_V\). Henriksson's (6) and the paired product give
\[
 \boxed{\quad f(t)=\operatorname{Tr}(T e^{itB}),\qquad
 \det(I-(z^2+\tfrac14)T)=\left(\frac{D(z)}{D(i/2)}\right)^2 .\quad}    \tag{C3}
\]
At a positive ordinate the two exponentials in \(D\) cancel to give \((1-z^2/\gamma^2)^{m_\gamma}\). After division by \(D(i/2)\), each parenthesis becomes \((\gamma^2-z^2)/(\gamma^2+1/4)\). The ordinary determinant counts the two signs at the same eigenvalue of \(T\), giving exponent \(2m_\gamma\). Square summability justifies the pairings and products. This calculation follows spectral identification. It supplies no independent argument for the location of the zeros.

## 5. Scope of the contribution

The contribution we document is a **specific verifiable chain of proofs**. It combines pointwise identification of the real-axis kernel from the integer source, reflection Gram positivity, marked boundary masses of the original graph, recovery of integer layer counts, and the whole-plane regularized product for the same compact inverse. See [Arithmetic](../lean/independent/Arithmetic.lean), [Realization](../lean/HPGenResult.lean), [FullSpectrum](../lean/HPGenFredholm.lean) and the [downstream statement with a common inverse](../lean/independent/Release.lean).

The evidence does not support priority claims for a Lean Hilbert–Pólya realization, a prime-power construction, passage from atomic weight to geometric multiplicity, use of upstream arithmetic estimates in place of the final RH theorem, or a determinant connected with \(\xi\). We claim no priority even for this particular combination. Independent reproduction of the other projects, a finite-precision algorithm from the arithmetic input and an explanation independent of upstream arithmetic bounds lie beyond this comparison.
