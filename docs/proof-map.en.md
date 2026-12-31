# Appendix · Proof and Lean correspondence from arithmetic capacity to spectral multiplicity

[English](proof-map.en.md) · [中文](proof-map.zh.md)

This appendix follows the dependencies of the assembled proof. Equation numbers are local. The inner product is linear in its second argument. A right shift on the half-line is extended by zero at the left. Source links point to Lean declarations in this package.

## 1. Statement and proof inputs

Write \(\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2\), with the removable values filled in, and \(F(z)=\xi(1/2+z)/2\). A nontrivial zero \(\rho\) satisfies \(\zeta(\rho)=0\), \(\rho\ne1\) and \(\rho\notin\{-2,-4,\ldots\}\). Set \(z_\rho=-i(\rho-1/2)\).

**Theorem.** There is a densely defined self-adjoint operator \(B\) with compact self-adjoint two-sided inverse \(K\). For every \(\rho\in\mathbb C\), \(t\in\mathbb R\) and \(z\in\mathbb C\),

\[
\begin{aligned}
 \rho\text{ is a nontrivial zero}
 &\iff I-z_\rho K\text{ is not invertible}
 \iff \exists\,0\ne u\in\operatorname{dom}B,\quad Bu=z_\rho u,\\
 \dim_{\mathbb C}\ker(B-tI)&=\operatorname{ord}_{1/2+it}\zeta,\\
 \sum_j|\kappa_j|^2&=\alpha<\infty,\qquad
 \prod_j (1-z\kappa_j)e^{z\kappa_j}=\frac{F(iz)}{F(0)} .
\end{aligned} \tag{1}
\]
Here \(\kappa_j\) are the diagonal entries of \(K\) in the specified orthonormal basis, and Section 5 defines \(\alpha\). Vanishing order is zero at a nonzero value. Equation (1) records the principal spectral conclusions of the assembly. The proof supplies the positive semidefiniteness instance, leaving no premise in the statement.

**Manuscript entry point.** [HPRelease.integerSource](../lean/independent/Release.lean#L49) uses the reconstructed integer-source kernel. [OneInverse](../lean/independent/Release.lean#L16) specifies the properties of a common compact inverse. [combine](../lean/independent/Release.lean#L35) identifies the two witnesses by uniqueness of the inverse and uses blockFinite for finite dimensionality. See the [new downstream check](../reproduction/records/release-check/Check.log).

[`Complete · Conclusion`](../lean/HPGenComplete.lean#L18) · [`Result · Realization`](../lean/HPGenResult.lean#L18) · [`Pencil · ExactInverse`](../lean/HPGenPencil.lean#L80) · [`Fredholm · NontrivialZero`](../lean/HPGenFredholm.lean#L21) · [`Fredholm · FullSpectrum`](../lean/HPGenFredholm.lean#L59)

**Entry point.** [`GlnAssembly · assembled`](../lean/GlnAssembly.lean#L8) applies [`GlnFacts · actualComplete`](../lean/GlnFacts.lean#L11) to the upstream [GaussianFoundations.Join.weilBound ℚ](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Assembly/RiemannHypothesis.lean#L17). The interface [`GlnInput · input`](../lean/GlnInput.lean#L14) uses definitional equality for the estimate. The class-group coordinates, measure and prime-place data are verified separately. The proof uses the trivial-character specialization of this deep arithmetic theorem.

## 2. From class-group windows to density of time shifts

**2.1. Windows.** The height homomorphism \(\ell\) has a continuous section \(\sigma\). The map \((y,u)\mapsto\sigma(y)u\) splits the idèle class group of \(\mathbb Q\) into logarithmic height and its compact kernel, equipped with Haar probability. The height pushforward is Lebesgue measure, and the product parametrization preserves measure. A degree-one place corresponds to a prime \(p\) at height \(\log p\). Integrating over the compact translation variable removes the compact phases by Haar invariance. Only finitely many primes occur at each height. The resulting real window satisfies the following quantifiers.

\[
\begin{gathered}
\forall\delta>0\ \exists f_0\in C_c(\mathbb R),\quad
f_0\ge0,\quad f_0\ne0,\quad
\operatorname{supp} f_0\subset[-\delta,\delta],\\
\exists C,Y\in\mathbb R\ \forall y\ge Y,\quad
\sum_{p\le e^{y+\delta}}\log p\, f_0(\log p-y)
 \le e^y\int_\mathbb R e^u f_0(u)\,du+C e^{y/2}.
\end{gathered} \tag{2}
\]
The same \(f_0\) works for all sufficiently large shifts. Both constants may depend on the window. The separate entry [`Complete · fromPrimeBudget`](../lean/HPGenComplete.lean#L44) takes (2) as its arithmetic input. The assembled proof also includes the passage from the class group to (2).

[`Main · WeilInput.trivial_character`](../lean/HPGenMain.lean#L34) · [`Bridge · split_measure`](../lean/HPGenBridge.lean#L101) · [`BridgePrimes · rationalPlaces_norm`](../lean/HPGenBridgePrimes.lean#L38) · [`BridgeRat · rationalClosure`](../lean/HPGenBridgeRat.lean#L27) · [`Compact · ProductBound.to_capacity`](../lean/HPGenCompact.lean#L47) · [`Fibre · Fibre.real_window`](../lean/HPGenFibre.lean#L38) · [`Window · RealWindow`](../lean/HPGenWindow.lean#L13)

**2.2. Arithmetic time source.** For \(t\ge0\) put \(N=\lfloor e^{t/2}\rfloor\) and

\[
 q(t)=\frac{e^{-t/4}}2\big[N(1-t/2)+\log(N!)\big],\quad
 0<q(t)\le\frac{e^{-t/4}}2(1+t/2),\quad
 \inf_{[0,1]}q\ge e^{-1/4}/4=:c_0 . \tag{3}
\]
For (3), combine \(\int_1^N\log u\,du\le\log(N!)\le\int_1^N\log u\,du+\log N\) with \(N\le e^{t/2}<N+1\). On \([0,1]\) we have \(N=1\). Set \(q(t)=0\) for \(t<0\). Choose \(f(v)=c f_0(v+\delta)\) with \(c>0\) so that \(\int e^{v/2}f(v)\,dv=1\). The support of \(f\) lies in \([-2\delta,0]\). The probability \(d\eta(a)=\tfrac12 e^{-a/4}f(-a/2)\,da\) is supported on \([0,4\delta]\). Write \(Xu(t)=tu(t)\) and let \(R_a\) be the right shift. A finite divisor rearrangement using \(\sum_{d\mid n}\Lambda(d)=\log n\), together with integration of the continuous terms, gives the causal convolution identity

\[
\begin{aligned}
 b*q&=\eta*(Xq),\\
 b(t)&=e^{-t/4}\left(2\int_{-t/2}^0 f(v)\,dv+
     \sum_{n\le e^{t/2}}\Lambda(n) f(\log n-t/2)\right)
       -e^{t/4}\int_{-t/2}^0 e^v f(v)\,dv,\quad t\ge0 .
\end{aligned} \tag{4}
\]
For \(t\ge4\delta\), (2) and the Chebyshev estimate for higher prime powers bound the prime-power contribution by \(e^{t/4}\int e^v f(v)\,dv+O_f(1)\). The growing term cancels the last term in (4). Thus \(b\le L\) for some \(L\ge0\). Since \(b*q\ge0\), testing \(L-b\ge0\) at \(r+1\) and using (3) gives

\[
 \int_r^{r+1}|b(a)|\,da\le L+L\|q\|_1/c_0\qquad(r\ge0). \tag{5}
\]
[`Bound · source_bounds`](../lean/HPGenBound.lean#L287) · [`Bound · source_first`](../lean/HPGenBound.lean#L310) · [`Bound · power_upper`](../lean/HPGenBound.lean#L105) · [`Bound · variation_of_convolution`](../lean/HPGenBound.lean#L19) · [`Causal · causal_all`](../lean/HPGenCausal.lean#L299) · [`Window · prepare`](../lean/HPGenWindow.lean#L144)

**2.3. Approximation.** Let \(M=\overline{\operatorname{span}_{\mathbb C}\{R_a q:a\ge0\}}\subseteq L^2(0,\infty)\). Suppose \(X^j q\in M\) for \(0\le j\le n\). The base case is immediate. With the window fixed, choose a smooth cutoff \(\chi\) equal to one on \([0,1]\) and zero on \([2,\infty)\). Put

\[
 H_T(t)=t^n\chi(t/(T+1)),\qquad
 V_T=\sum_{j=0}^{n}\int_0^{2(T+1)}
     \frac{H_T^{(j)}(a)}{j!}b(a)R_a(X^j q)\,da .
\]
Shift invariance implies \(V_T\in M\). Expand \(H_T(t)\) about \(a\) using \(\|H_T^{(n+1)}\|_\infty\le D_n/(T+1)\). Denote the error by \(E_T=H_T(b*q)-V_T\), with pointwise multiplication outside the parentheses. Then

\[
 |E_T(t)|\le\frac{D_n}{T+1}
  \big((|b|\,\mathbf1_{[0,2(T+1)]})*(X^{n+1}q)\big)(t).
\]
By (3) and (5), the error has \(L^1\) norm \(O_{f,n}(1)\). Summing over unit strips gives \(L^\infty\) norm \(O_{f,n}((T+1)^{-1})\), hence \(L^2\) error \(O_{f,n}((T+1)^{-1/2})\). Letting \(T\to\infty\) in (4) gives \(X^n(\eta*(Xq))\in M\). Expand with \(t=a+(t-a)\) and subtract the terms containing \(X^j q,\ j\le n\). This leaves \(\eta*(X^{n+1}q)\in M\). Only now let \(\delta\downarrow0\). Strong continuity of the shifts gives \(X^{n+1}q\in M\).

For \(u\perp M\), all moments of \(uq\) vanish. Cauchy–Schwarz and (3) give exponential moments in a neighborhood of zero. Moment uniqueness applied to real and imaginary parts yields \(uq=0\) almost everywhere. Strict positivity gives

\[
 M=L^2(0,\infty). \tag{6}
\]

[`Taylor · taper_bound`](../lean/HPGenTaylor.lean#L199) · [`Taylor · source_delay_of_reads`](../lean/HPGenTaylor.lean#L308) · [`Moment · all_moments`](../lean/HPGenMoment.lean#L319) · [`Moment · total_of_moments`](../lean/HPGenMoment.lean#L147) · [`Closure · time_closure`](../lean/HPGenClosure.lean#L29) · [`GlnFacts · actualClosure`](../lean/GlnFacts.lean#L6)

## 3. Four transform identities for a single pair of columns

Use \(\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)\). By (3), \(Q\) is analytic on \(\Re s>-1/4\). Define

\[
 Q(s)=\int_0^\infty q(t)e^{-st}\,dt,\qquad
 W(z)=\tfrac14(1/2+z)^3\Gamma_{\mathbb R}(1/2+z).
\]
On \(\Re s>1/4\), exchange the sum over integers with integration and set \(w=1/2+2s\). This gives \(Q(s)=(w-1)\zeta(w)/w^2\). Analytic continuation yields

\[
 F(z)=W(z)Q(z/2)\qquad (\Re z>-1/2). \tag{7}
\]
The product representation passes through the removable point \(z=1/2\). Positivity of \(q\) and evenness of \(F\) give \(F(x)>0\) for all real \(x\).

[`Xi · centerXi`](../lean/HPGenXi.lean#L19) · [`Laplace · q_euler`](../lean/HPGenLaplace.lean#L136) · [`Laplace · q_analytic`](../lean/HPGenLaplace.lean#L189) · [`Laplace · center_eq`](../lean/HPGenLaplace.lean#L246) · [`LaplacePos · center_pos`](../lean/HPGenLaplacePos.lean#L63)

For \(0<h<1/2\), let \(\mu_h,\nu_h\) be the respective pushforwards from \(0<u<1\) to the positive half-line by \(a=-\log u\) of

\[
 \frac{\pi^h}{\Gamma(h)}u^{1/4-h/2-1}(1-u)^{h-1}\,du,\qquad
 h u^{1/4+h/2-1}\,du .
\]
Write \(T_\lambda u=\int R_a u\,d\lambda(a)\). The beta integral yields

\[
 \frac{W(2s-h)}{W(2s+h)}
    =(1-\mathcal L\nu_h(s))^3\mathcal L\mu_h(s)
        \quad(\Re s\ge0).
\]
Take \(f_h(t)=e^{-ht/2}q(t)\) and \(g_h=(I-T_{\nu_h})^3T_{\mu_h}(e^{h\,\cdot/2}q)\). Both tilted sources lie in \(L^1\cap L^2\) by (3). The angular-frequency Fourier transform and the probes \(e_x(t)=e^{-xt/2}\) give

\[
\begin{array}{ll}
 \widehat f_h(\omega)=F(2i\omega+h)/W(2i\omega+h),&
 \widehat g_h(\omega)=F(2i\omega-h)/W(2i\omega+h),\\
 \langle f_h,e_x\rangle=F(x+h)/W(x+h),&
 \langle g_h,e_x\rangle=F(x-h)/W(x+h).
\end{array} \tag{8}
\]
The top row uses the kernel \(e^{-i\omega t}\) and holds almost everywhere for the Plancherel measure. The bottom row holds for every \(x>0\). Both columns have the same denominators, involving only the nonvanishing \(W\).

[`Gamma · shifted_ratio`](../lean/HPGenGamma.lean#L141) · [`Filter · transmit_fourier`](../lean/HPGenFilter.lean#L41) · [`Filter · transmit_real`](../lean/HPGenFilter.lean#L31) · [`Response · physicalResponse`](../lean/HPGenResponse.lean#L27)

## 4. Reflected projection, Gram limit and extension to the real axis

Evenness and conjugation symmetry give \(F(2i\omega-h)=\overline{F(2i\omega+h)}\). Multiplying the top row of (8) by the same shift phases in each column and using Plancherel gives, for every pair of delays,

\[
 \langle R_a f_h,R_b f_h\rangle=\langle R_a g_h,R_b g_h\rangle .
\]
Multiplication by \(e^{-ht/2}\) is bounded with dense range and sends \(R_a q\) to \(e^{-ha/2}R_a f_h\). By (6), the initial column has dense span. Equality of all Gram entries respects every linear relation, so \(R_a f_h\mapsto R_a g_h\) extends to an isometric embedding \(V_h\). With \(r_h(x)=F(x-h)/F(x+h)\), the bottom row of (8) gives \(V_h^*e_x=r_h(x)e_x\). For \(\Pi_h=I-V_hV_h^*\),

\[
 \frac{\langle\Pi_h e_x,\Pi_h e_y\rangle}{4h}
 =\frac{2(1-r_h(x)r_h(y))}{4h(x+y)}
 \longrightarrow L(x,y)=\frac{m(x)+m(y)}{x+y},\qquad
 m(x)=F'(x)/F(x). \tag{9}
\]
The factor \(4h\) follows from \(\partial_h r_h(x)|_{h=0}=-2m(x)\). The limit is taken on each finite Gram matrix, giving positive semidefiniteness for \(x,y>0\). Set \(P(x,y)=F(x)F(y)L(x,y)\). The numerator \(F'(x)F(y)+F(x)F'(y)\) vanishes at \(x=-y\). Entire divided differences realize its quotient by \(x+y\) as a bivariate entire function \(P\). Dividing by \(F(x)F(y)\) yields a continuous kernel on the real plane with \(L(x,-x)=m'(x)\).

To see how positivity crosses zero, include zero by continuity. Repeatedly apply \(g\mapsto(g(x)-g(0))/x\) in the row variable of \(P\) and in the column variable. For any finite set of orders, apply all required row functionals and their paired column functionals to the same Gram matrix. Congruence and \(x\downarrow0\) give positive semidefinite Taylor coefficient matrices. Evaluate truncated monomial vectors against those matrices, take the entire series limit on any finite set of real arguments, and apply diagonal congruence by \(1/F(x)\).

Finally, use individual probes and the two-point vector \((1,-1)\) in (9) to obtain \(m(x)/x\ge m(y)/y\ge0\) for \(0<x<y\). Monotonicity of \(Q\) on the positive real axis and the gamma recurrence give \(F(x+2)\le125(x+1)F(x)\). The mean value theorem for \(\log F\) on \([x,x+2]\) implies \(m(y)/y\le\log(125(x+1))/(2x)\) for \(y\ge x+2\), hence \(L(y,y)\to0\).

[`Theta · theta_equalGram`](../lean/HPGenTheta.lean#L44) · [`Reflect · ReflectionFrame.project`](../lean/HPGenReflect.lean#L66) · [`Theta · theta_psd`](../lean/HPGenTheta.lean#L86) · [`Series · xiL`](../lean/HPGenSeries.lean#L341) · [`Jets · joint_of_positive`](../lean/HPGenJets.lean#L143) · [`Chain · theta_joint`](../lean/HPGenChain.lean#L55) · [`LaplacePos · center_step_le`](../lean/HPGenLaplacePos.lean#L100) · [`Decay · xiDecay`](../lean/HPGenDecay.lean#L84)

## 5. Self-adjointness of the difference graph and zero location

Let \(v_x\) be the kernel vectors of the complex reproducing kernel Hilbert space. They have dense span and \(\langle v_x,v_y\rangle=L(x,y)\). Write \(\alpha=\|v_0\|^2\). Define the closed subspace

\[
 G=\overline{\operatorname{span}_{\mathbb C}
       \{(v_x-v_y,-i(xv_x-yv_y)):x,y\in\mathbb R\}} . \tag{10}
\]
The identity \((x+y)L(x,y)=m(x)+m(y)\) gives symmetry on all pairs of graph generators. Since \(v_y\to0\) as \(y\to+\infty\), the first coordinate has dense range. Thus \(G\) has no nonzero vertical vector. Write \(A\) for its operator. Putting \(x=-1,1\), respectively, in the generators shows that the ranges of \(I+iA\) and \(I-iA\) contain nonzero multiples of all kernel vectors except at one parameter each. Continuity gives dense ranges. The closed symmetric operator \(A\) is therefore self-adjoint.

For \(\Re z\ne0\), the graph pencil \((u,Au)\mapsto zu-iAu\) has a holomorphic inverse. Write

\[
 R(z)=\langle v_0,(z-iA)^{-1}v_0\rangle,\qquad
 (x-iA)^{-1}v_0=(v_0-v_x)/x\quad(x\in\mathbb R\setminus\{0\}).
\]
Thus \(m(x)=\alpha x-x^2R(x)\). Analytically continue the cross-multiplied identity from a real tail to the right half-plane,

\[
 F'(z)=\big(\alpha z-z^2 R(z)\big)F(z). \tag{11}
\]
At a zero of order \(r\), the vanishing order on the left would be \(r-1\) and on the right at least \(r\), a contradiction. Evenness excludes zeros in the left half-plane. This argument avoids dividing by \(F\) on the domain under investigation. Zero location precedes multiplicity recovery and the determinant.

[`Kernel · vec_inner`](../lean/HPGenKernel.lean#L52) · [`Graph · G`](../lean/HPGenGraph.lean#L19) · [`Graph · difference_selfAdjoint`](../lean/HPGenGraph.lean#L181) · [`Zero · pencil_invertible`](../lean/HPGenZero.lean#L138) · [`Zero · graphReadout_real`](../lean/HPGenZero.lean#L203) · [`Xi · centerXi_ne_off_axis`](../lean/HPGenXi.lean#L76) · [`Xi · zeta_critical_all`](../lean/HPGenXi.lean#L107)

## 6. Boundary weights and conservation of atomic mass

Let \(P_t\) project onto the eigenspace of \(A\) at frequency \(t\). The Abel operators \(\epsilon(\epsilon+it-iA)^{-1}\) act identically there and converge strongly to zero on the orthogonal complement. Check this first on the range of \(A-tI\), then on its closure by contractivity. The logarithmic derivative residue in (11) gives, for \(t\ne0\),

\[
 w(t):=\Re\lim_{\epsilon\downarrow0}\epsilon R(\epsilon+it)
     =\|P_t v_0\|^2
     =\frac{\operatorname{ord}_{it}F}{t^2}
     =\frac{\operatorname{ord}_{1/2+it}\zeta}{t^2}. \tag{12}
\]
Here \(F(0)>0\), and zero is not an eigenvalue of the graph operator. An eigenvector orthogonal to \(v_0\) is orthogonal to every \(v_x\), by symmetry tested against the generators of (10) involving \(v_0\). Each eigenspace of the graph operator thus has dimension at most one. In (12) the mass of the marked vector first carries the multiplicity.

[`Atom · abel_strong`](../lean/HPGenAtom.lean#L117) · [`Atom · readoutMass_projection`](../lean/HPGenAtom.lean#L131) · [`Residue · readoutMass_eq`](../lean/HPGenResidue.lean#L116) · [`Order · line_order`](../lean/HPGenOrder.lean#L38) · [`Atom · pole_detected`](../lean/HPGenAtom.lean#L142) · [`Atom · graph_zero_not_eigen`](../lean/HPGenAtom.lean#L197)

**Exhaustion of the mass.** Put \(W_+=\sum_{t>0}w(t)\). Symmetry and Bessel's inequality give \(2W_+\le\alpha\). For a disk of radius \(r\), let \(S_r\) be the finite set of all real \(t\) with \(F(it)=0\) and \(|t|\le r\). Set

\[
 H_r(z)=\frac{\alpha z-F'(z)/F(z)}{z^2}
                 -\sum_{t\in S_r}\frac{w(t)}{z-it}.
\]
By (12) the nonzero poles in the disk are removable, including those on the circle. At zero the numerator vanishes, and its derivative vanishes because \(\alpha-m(x)/x=\alpha-\|v_x\|^2\to0\). The resolvent bound and evenness yield \(|\Re z|\,|H_r(z)|\le2\alpha\) off the imaginary axis. On the circle \(|z^2+r^2|=2r|\Re z|\). The maximum modulus principle for \((z^2+r^2)H_r(z)\) gives

\[
 |H_r(x)|\le 4\alpha/r,\qquad
 \alpha-\|v_x\|^2\le 2W_++4\alpha x/r\qquad(0<x<r).
\]
First let \(r\to\infty\) at fixed \(x\), then \(x\to\infty\). The decay from Section 4 and the Bessel bound yield

\[
 2\sum_{t>0}w(t)=\alpha . \tag{13}
\]
Thus \(v_0\) belongs to the closed span of the atomic vectors \(P_t v_0\). This subspace is invariant under each real-parameter resolvent \((x-iA)^{-1},\ x\ne0\). The formula in Section 5 puts every \(v_x\) in the same subspace, so it exhausts the graph Hilbert space.

[`ConserveRegular · circle_bound`](../lean/HPGenConserveRegular.lean#L50) · [`Conserve · rest_regular`](../lean/HPGenConserve.lean#L44) · [`Conserve · finite_cover_ineq`](../lean/HPGenConserve.lean#L96) · [`Conserve · conservation`](../lean/HPGenConserve.lean#L130) · [`Conserve · Axis.eigenvectors_total`](../lean/HPGenConserve.lean#L154)

## 7. From integer layers to geometric multiplicity

Use all positive real frequencies as indices, with no supplied zero list. Put

\[
 n(t)=\lfloor t^2w(t)\rfloor,\quad
 \mathcal I=\{(t,j,\varepsilon):t>0,\ 0\le j<n(t),\ j\in\mathbb N,\
                    \varepsilon\in\{-1,1\}\},\quad
 b_{(t,j,\varepsilon)}=\varepsilon t .
\]
Equation (12) makes the floor exact. Define \(B\) on \(\ell^2(\mathcal I)\) as the maximal diagonal multiplier,

\[
 \operatorname{dom}B=\{u:(b_j u_j)_j\in\ell^2(\mathcal I)\},
 \qquad(Bu)_j=b_j u_j .
\]
Finitely supported vectors lie in the domain and are dense. Testing on each coordinate forces every vector of the adjoint domain to belong to this domain, with the same action. At \(t\ne0\) the eigenspace has exactly \(n(|t|)\) coordinates. At zero it is trivial. The diagonal multiplier \(K\) with entries \(\kappa_j=1/b_j\) satisfies

\[
 \sum_j|\kappa_j|^2=2\sum_{t>0}\frac{n(t)}{t^2}=\alpha,\quad
 BK=I,\quad KB|_{\operatorname{dom}B}=I|_{\operatorname{dom}B}.
\]
Square summability gives boundedness and finite-rank approximation. Thus \(K\) is a compact self-adjoint Hilbert–Schmidt operator. The original graph \(A\) and the counted operator \(B\) act on different spaces. The proof neither assumes simplicity of zeros nor claims unitary equivalence of \(A\) and \(B\).

[`Layers · count`](../lean/HPGenLayers.lean#L15) · [`ReadDet · recovered_layers`](../lean/HPGenReadDet.lean#L28) · [`Counted · B_selfAdjoint`](../lean/HPGenCounted.lean#L230) · [`Counted · actual_inverse`](../lean/HPGenCounted.lean#L261) · [`Rank · actual_rank`](../lean/HPGenRank.lean#L98) · [`Probe · blockFinite`](../lean/independent/Probe.lean#L25)

## 8. Regularized determinant and full-plane identification

By (13) and pairing of opposite frequencies, for \(x>0\) one has

\[
 R(x)=\sum_{t>0}\frac{2x w(t)}{x^2+t^2},\qquad
 \frac{F'(x)}{F(x)}=\alpha x-x^2 R(x)=
           \sum_{t>0}\frac{2x n(t)}{x^2+t^2}.
\]
The sum on the right is the logarithmic derivative of the entire product \(D(x)=\prod_{t>0}(1+x^2/t^2)^{n(t)}\), with locally uniform convergence by (13). Use the identity near the origin, \(D(0)=1\), \(F(0)\ne0\) and analytic uniqueness to deduce \(D(z)=F(z)/F(0)\) throughout the plane. For \(\operatorname{reg}(u)=(1-u)e^u\), the estimate \(|\operatorname{reg}(u)-1|\le3|u|^2\) holds when \(|u|\le1\). Thus opposite signs can be paired in

\[
 \det{}_2(I-zK)=\prod_j\operatorname{reg}(z\kappa_j)
  =D(iz)=\frac{F(iz)}{F(0)}=\frac{\xi(1/2+iz)}{\xi(1/2)} . \tag{14}
\]
Lean's `HasProd` and `diagonalDet` state (14) in the given diagonal basis. The formalized determinant result concerns this spectral product. By the Fredholm alternative for the compact operator \(zK\), \(I-zK\) fails to be invertible exactly when \(zK\) has a nonzero fixed vector. The two-sided inverse converts this to \(By=zy\) on the domain, including the case of frequency zero. If \(I-zK\) is invertible then \(K(I-zK)^{-1}\) is a bounded inverse of \(B-zI\). This proves (1) and excludes additional spectrum.

[`Parseval · expand_of_total`](../lean/HPGenParseval.lean#L156) · [`Layers · reg_bound`](../lean/HPGenLayers.lean#L30) · [`ReadDet · graph_determinant`](../lean/HPGenReadDet.lean#L34) · [`Conserve · Axis.det₂_full`](../lean/HPGenConserve.lean#L149) · [`Pencil · exactInverse`](../lean/HPGenPencil.lean#L91) · [`Fredholm · pencil_fredholm`](../lean/HPGenFredholm.lean#L11) · [`Fredholm · ExactInverse.full`](../lean/HPGenFredholm.lean#L71) · [`Probe · inverseUnique`](../lean/independent/Probe.lean#L42)

## 9. Arithmetic data, identification and logical scope

**Arithmetic input.** The main theorem uses `xiL`. A downstream proof sets \(F_q(x)=\Re(W(|x|)Q(|x|/2))\) and constructs \(L_q\) from real derivatives and the quotient in (9), with a punctured limit at \(x=-y\). Equation (7), evenness and continuity give \(L_q=L\). The same spectral realization can thus be specified by the integer source, integration, gamma factors and limits. The positivity proof still uses the upstream theorem. The construction uses exact infinite data and supplies no floating-point reconstruction algorithm.

[`Arithmetic · arithmeticB`](../lean/independent/Arithmetic.lean#L18) · [`Arithmetic · sourceL_eq`](../lean/independent/Arithmetic.lean#L38) · [`Arithmetic · sourceModel`](../lean/independent/Arithmetic.lean#L67)

**Strength of the input.** For \(\Re s>0\), if \(Q(s)=0\), the nonzero square-integrable exponential \(e^{-\bar s t}\) is orthogonal to all \(R_a q\), contradicting (6). Thus (6), (7) and the functional equation already suffice for zero location. The short proof is implemented in a separate check module. Section 5 gives another route through the Gram kernel and resolvent. Both share the same strong arithmetic estimate. The determinant and multiplicity results implement and verify the spectral information downstream of zero location.

[`Early · viaDensity`](../lean/independent/Early.lean#L75) · [`Early · early`](../lean/independent/Early.lean#L106) · [`Probe · viaGram`](../lean/independent/Probe.lean#L16) · [`Probe · projection`](../lean/independent/Probe.lean#L10)
