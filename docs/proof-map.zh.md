# 附录　从算术容量界到计重谱的证明与 Lean 对照

[English](proof-map.en.md) · [中文](proof-map.zh.md)

本附录沿最终证明依赖逐段给出可复核的推导。式号仅在本附录内使用。内积对第二个变量线性，所有平移均在正半轴向右并在左侧补零。源码链接指向本包的 Lean 声明。

## 1　结论与逻辑入口

令 \(\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2\)，在可去点取延拓值，并令 \(F(z)=\xi(1/2+z)/2\)。称 \(\rho\) 为非平凡零点，指 \(\zeta(\rho)=0\)、\(\rho\ne1\) 且 \(\rho\notin\{-2,-4,\ldots\}\)。置 \(z_\rho=-i(\rho-1/2)\)。

**定理。** 存在稠密定义的自伴算子 \(B\) 及其紧自伴双侧逆 \(K\)。对每个 \(\rho\in\mathbb C\)、\(t\in\mathbb R\) 与 \(z\in\mathbb C\)，有

\[
\begin{aligned}
 \rho\text{ 为非平凡零点}
 &\iff I-z_\rho K\text{ 不可逆}
 \iff \exists\,0\ne u\in\operatorname{dom}B,\quad Bu=z_\rho u,\\
 \dim_{\mathbb C}\ker(B-tI)&=\operatorname{ord}_{1/2+it}\zeta,\\
 \sum_j|\kappa_j|^2&=\alpha<\infty,\qquad
 \prod_j (1-z\kappa_j)e^{z\kappa_j}=\frac{F(iz)}{F(0)} .
\end{aligned} \tag{1}
\]
其中 \(\kappa_j\) 为 \(K\) 在指定正交归一基上的对角元，\(\alpha\) 在第 5 节定义。零点之外的消失阶取零。式 (1) 是组装定理的主要谱论部分。定义中的正性实例由证明提供，命题无外加实参。

**手稿入口**　[HPRelease.integerSource](../lean/independent/Release.lean#L49) 使用重建的整数源核，以 [OneInverse](../lean/independent/Release.lean#L16) 表达同一个紧逆的性质。[combine](../lean/independent/Release.lean#L35) 通过双侧逆唯一性合并原见证，并使用 blockFinite 单独给出各层有限维性。见[本次增量检查](../reproduction/records/release-check/Check.log)。

[`Complete · Conclusion`](../lean/HPGenComplete.lean#L18) · [`Result · Realization`](../lean/HPGenResult.lean#L18) · [`Pencil · ExactInverse`](../lean/HPGenPencil.lean#L80) · [`Fredholm · NontrivialZero`](../lean/HPGenFredholm.lean#L21) · [`Fredholm · FullSpectrum`](../lean/HPGenFredholm.lean#L59)

**入口。** [`GlnAssembly · assembled`](../lean/GlnAssembly.lean#L8) 将上游 [GaussianFoundations.Join.weilBound ℚ](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Assembly/RiemannHypothesis.lean#L17) 代入 [`GlnFacts · actualComplete`](../lean/GlnFacts.lean#L11)。[`GlnInput · input`](../lean/GlnInput.lean#L14) 通过定义相等接入界，类群坐标、测度与素位数据另行验证。最终只需这条容量界的平凡特征特例。本文证明从该深层算术结果出发。

## 2　从类群窗口到时间平移稠密性

**2.1　窗口。** 高度同态 \(\ell\) 配有连续截面 \(\sigma\)。用 \((y,u)\mapsto\sigma(y)u\) 将有理数域的伊代尔类群按对数高度与紧核分解，紧核取概率 Haar 测度。高度推前是 Lebesgue 测度，乘积坐标保测。一次素位对应素数 \(p\)，其高度为 \(\log p\)。对紧核的平移变量积分，利用 Haar 不变性消去各素数的紧相位。固定高度下只涉及有限个素数。所得实窗满足以下量词。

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
同一 \(f_0\) 服务所有大平移，\(C,Y\) 可随窗口变化。[`Complete · fromPrimeBudget`](../lean/HPGenComplete.lean#L44) 把 (2) 单列为充分输入。实际组装还包括从类群到 (2) 的步骤。

[`Main · WeilInput.trivial_character`](../lean/HPGenMain.lean#L34) · [`Bridge · split_measure`](../lean/HPGenBridge.lean#L101) · [`BridgePrimes · rationalPlaces_norm`](../lean/HPGenBridgePrimes.lean#L38) · [`BridgeRat · rationalClosure`](../lean/HPGenBridgeRat.lean#L27) · [`Compact · ProductBound.to_capacity`](../lean/HPGenCompact.lean#L47) · [`Fibre · Fibre.real_window`](../lean/HPGenFibre.lean#L38) · [`Window · RealWindow`](../lean/HPGenWindow.lean#L13)

**2.2　算术时间源。** 写 \(N=\lfloor e^{t/2}\rfloor\)，在 \(t\ge0\) 取

\[
 q(t)=\frac{e^{-t/4}}2\big[N(1-t/2)+\log(N!)\big],\quad
 0<q(t)\le\frac{e^{-t/4}}2(1+t/2),\quad
 \inf_{[0,1]}q\ge e^{-1/4}/4=:c_0 . \tag{3}
\]
式 (3) 的上、下界可由积分比较 \(\int_1^N\log u\,du\le\log(N!)\le\int_1^N\log u\,du+\log N\) 和 \(N\le e^{t/2}<N+1\) 得到。在 \([0,1]\) 上 \(N=1\)。令 \(q(t)=0\) 于负半轴。取 \(f(v)=c f_0(v+\delta)\)，其中 \(c>0\) 使 \(\int e^{v/2}f(v)\,dv=1\)。\(f\) 支于 \([-2\delta,0]\)。概率测度 \(d\eta(a)=\tfrac12 e^{-a/4}f(-a/2)\,da\) 支于 \([0,4\delta]\)。写 \(Xu(t)=tu(t)\)，\(R_a\) 为右移。由有限除数重排 \(\sum_{d\mid n}\Lambda(d)=\log n\) 及连续项积分，得到因果卷积恒等式

\[
\begin{aligned}
 b*q&=\eta*(Xq),\\
 b(t)&=e^{-t/4}\left(2\int_{-t/2}^0 f(v)\,dv+
     \sum_{n\le e^{t/2}}\Lambda(n) f(\log n-t/2)\right)
       -e^{t/4}\int_{-t/2}^0 e^v f(v)\,dv,\quad t\ge0 .
\end{aligned} \tag{4}
\]
由 (2) 及高次素数幂的 Chebyshev 估计，对 \(t\ge4\delta\)，素数幂项至多为 \(e^{t/4}\int e^v f(v)\,dv+O_f(1)\)，其增长项与 (4) 的末项抵消。于是 \(b\le L\)，可取 \(L\ge0\)。因 \(b*q\ge0\)，在 \(r+1\) 处用 (3) 检验非负函数 \(L-b\)，有

\[
 \int_r^{r+1}|b(a)|\,da\le L+L\|q\|_1/c_0\qquad(r\ge0). \tag{5}
\]
[`Bound · source_bounds`](../lean/HPGenBound.lean#L287) · [`Bound · source_first`](../lean/HPGenBound.lean#L310) · [`Bound · power_upper`](../lean/HPGenBound.lean#L105) · [`Bound · variation_of_convolution`](../lean/HPGenBound.lean#L19) · [`Causal · causal_all`](../lean/HPGenCausal.lean#L299) · [`Window · prepare`](../lean/HPGenWindow.lean#L144)

**2.3　逼近。** 令 \(M=\overline{\operatorname{span}_{\mathbb C}\{R_a q:a\ge0\}}\subseteq L^2(0,\infty)\)。设 \(X^j q\in M\) 对 \(0\le j\le n\) 成立，初始情形直接成立。固定窗后取光滑截断 \(\chi\)，在 \([0,1]\) 上为一，在 \([2,\infty)\) 上为零。置

\[
 H_T(t)=t^n\chi(t/(T+1)),\qquad
 V_T=\sum_{j=0}^{n}\int_0^{2(T+1)}
     \frac{H_T^{(j)}(a)}{j!}b(a)R_a(X^j q)\,da .
\]
\(M\) 对所有右移不变，故 \(V_T\in M\)。在 \(a\) 展开 \(H_T(t)\)，用 \(\|H_T^{(n+1)}\|_\infty\le D_n/(T+1)\)，以 \(E_T=H_T(b*q)-V_T\) 表示误差，括号外的乘法为逐点乘法。则

\[
 |E_T(t)|\le\frac{D_n}{T+1}
  \big((|b|\,\mathbf1_{[0,2(T+1)]})*(X^{n+1}q)\big)(t).
\]
由 (3)、(5)，误差的 \(L^1\) 范数为 \(O_{f,n}(1)\)，逐单位段求和得 \(L^\infty\) 范数为 \(O_{f,n}((T+1)^{-1})\)。故 \(L^2\) 误差为 \(O_{f,n}((T+1)^{-1/2})\)。用 (4) 令 \(T\to\infty\)，得 \(X^n(\eta*(Xq))\in M\)。按 \(t=a+(t-a)\) 展开，减去含 \(X^j q,\ j\le n\) 的项，剩下 \(\eta*(X^{n+1}q)\in M\)。此后才令 \(\delta\downarrow0\)，由右移强连续性得 \(X^{n+1}q\in M\)。

若 \(u\perp M\)，则 \(uq\) 的矩全为零，且由 Cauchy–Schwarz 和 (3) 有原点邻域内的指数矩。矩唯一性应用于实、虚部推出 \(uq=0\) 几乎处处。由严格正性，

\[
 M=L^2(0,\infty). \tag{6}
\]

[`Taylor · taper_bound`](../lean/HPGenTaylor.lean#L199) · [`Taylor · source_delay_of_reads`](../lean/HPGenTaylor.lean#L308) · [`Moment · all_moments`](../lean/HPGenMoment.lean#L319) · [`Moment · total_of_moments`](../lean/HPGenMoment.lean#L147) · [`Closure · time_closure`](../lean/HPGenClosure.lean#L29) · [`GlnFacts · actualClosure`](../lean/GlnFacts.lean#L6)

## 3　同一对反射列的四个读数

令 \(\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)\)。由 (3) 可知 \(Q\) 在 \(\Re s>-1/4\) 解析。取

\[
 Q(s)=\int_0^\infty q(t)e^{-st}\,dt,\qquad
 W(z)=\tfrac14(1/2+z)^3\Gamma_{\mathbb R}(1/2+z).
\]
在 \(\Re s>1/4\) 按整数求和换序，令 \(w=1/2+2s\)，得到 \(Q(s)=(w-1)\zeta(w)/w^2\)。由解析唯一性，

\[
 F(z)=W(z)Q(z/2)\qquad (\Re z>-1/2). \tag{7}
\]
乘积形式穿过 \(z=1/2\) 的可去点。由 \(q>0\) 和 \(F\) 的偶性，\(F(x)>0\) 对全部实数成立。

[`Xi · centerXi`](../lean/HPGenXi.lean#L19) · [`Laplace · q_euler`](../lean/HPGenLaplace.lean#L136) · [`Laplace · q_analytic`](../lean/HPGenLaplace.lean#L189) · [`Laplace · center_eq`](../lean/HPGenLaplace.lean#L246) · [`LaplacePos · center_pos`](../lean/HPGenLaplacePos.lean#L63)

取 \(0<h<1/2\)，将以下两份有限测度由 \(0<u<1\) 经 \(a=-\log u\) 推到正半轴，分别记为 \(\mu_h,\nu_h\)。

\[
 \frac{\pi^h}{\Gamma(h)}u^{1/4-h/2-1}(1-u)^{h-1}\,du,\qquad
 h u^{1/4+h/2-1}\,du .
\]
记 \(T_\lambda u=\int R_a u\,d\lambda(a)\)。Beta 积分给出

\[
 \frac{W(2s-h)}{W(2s+h)}
    =(1-\mathcal L\nu_h(s))^3\mathcal L\mu_h(s)
        \quad(\Re s\ge0).
\]
取 \(f_h(t)=e^{-ht/2}q(t)\)、\(g_h=(I-T_{\nu_h})^3T_{\mu_h}(e^{h\,\cdot/2}q)\)。由 (3) 两个倾斜源均在 \(L^1\cap L^2\)。用角频率 Fourier 变换和探针 \(e_x(t)=e^{-xt/2}\) 得

\[
\begin{array}{ll}
 \widehat f_h(\omega)=F(2i\omega+h)/W(2i\omega+h),&
 \widehat g_h(\omega)=F(2i\omega-h)/W(2i\omega+h),\\
 \langle f_h,e_x\rangle=F(x+h)/W(x+h),&
 \langle g_h,e_x\rangle=F(x-h)/W(x+h).
\end{array} \tag{8}
\]
上行等式的 Fourier 核为 \(e^{-i\omega t}\)，在 Plancherel 测度下几乎处处成立，下行对每个 \(x>0\) 成立。两列的分母相同，均只含无零的 \(W\)。

[`Gamma · shifted_ratio`](../lean/HPGenGamma.lean#L141) · [`Filter · transmit_fourier`](../lean/HPGenFilter.lean#L41) · [`Filter · transmit_real`](../lean/HPGenFilter.lean#L31) · [`Response · physicalResponse`](../lean/HPGenResponse.lean#L27)

## 4　反射投影、Gram 极限与实轴闭合

偶性与共轭对称给 \(F(2i\omega-h)=\overline{F(2i\omega+h)}\)。对任意两次延迟，(8) 的上行乘入相同延迟相位后，由 Plancherel 得

\[
 \langle R_a f_h,R_b f_h\rangle=\langle R_a g_h,R_b g_h\rangle .
\]
乘 \(e^{-ht/2}\) 是有界稠密像算子，把 \(R_a q\) 送到 \(e^{-ha/2}R_a f_h\)。由 (6) 得初始列的闭包为全空间。Gram 等式保证 \(R_a f_h\mapsto R_a g_h\) 对所有线性关系相容，故延拓为等距嵌入 \(V_h\)。令 \(r_h(x)=F(x-h)/F(x+h)\)。由 (8) 下行得 \(V_h^*e_x=r_h(x)e_x\)。对 \(\Pi_h=I-V_hV_h^*\)，

\[
 \frac{\langle\Pi_h e_x,\Pi_h e_y\rangle}{4h}
 =\frac{2(1-r_h(x)r_h(y))}{4h(x+y)}
 \longrightarrow L(x,y)=\frac{m(x)+m(y)}{x+y},\qquad
 m(x)=F'(x)/F(x). \tag{9}
\]
因 \(\partial_h r_h(x)|_{h=0}=-2m(x)\)，上式的归一化常数为 \(4h\)。极限只在每个有限 Gram 表中取，给出 \(x,y>0\) 上的正半定性。令 \(P(x,y)=F(x)F(y)L(x,y)\)。分子 \(F'(x)F(y)+F(x)F'(y)\) 在 \(x=-y\) 消失。用整函数差商除以 \(x+y\) 构造二元整函数 \(P\)，再除以 \(F(x)F(y)\) 得全实轴连续核，反对角线上有 \(L(x,-x)=m'(x)\)。

为说明正性如何跨过原点，先用连续性补入零。对 \(P\) 的行变量反复施加 \(g\mapsto(g(x)-g(0))/x\)，对列变量施加相同的操作。对任何有限阶数表，应把所需的所有行泛函及其配对列同时施加于同一 Gram 表。由合同变换和 \(x\downarrow0\) 得到半正定 Taylor 系数表。将截断的幂向量代入该表，在任意有限组实参数上取整级数极限，再作 \(1/F(x)\) 的对角合同，得到全实轴正性。

最后，对 \(0<x<y\) 用单点和双点向量 \((1,-1)\) 测试 (9)，得 \(m(x)/x\ge m(y)/y\ge0\)。由 \(Q\) 在正实轴递减及 Gamma 递推，\(F(x+2)\le125(x+1)F(x)\)。在 \([x,x+2]\) 对 \(\log F\) 用中值定理，得 \(m(y)/y\le\log(125(x+1))/(2x)\) 对 \(y\ge x+2\) 成立，故 \(L(y,y)\to0\)。

[`Theta · theta_equalGram`](../lean/HPGenTheta.lean#L44) · [`Reflect · ReflectionFrame.project`](../lean/HPGenReflect.lean#L66) · [`Theta · theta_psd`](../lean/HPGenTheta.lean#L86) · [`Series · xiL`](../lean/HPGenSeries.lean#L341) · [`Jets · joint_of_positive`](../lean/HPGenJets.lean#L143) · [`Chain · theta_joint`](../lean/HPGenChain.lean#L55) · [`LaplacePos · center_step_le`](../lean/HPGenLaplacePos.lean#L100) · [`Decay · xiDecay`](../lean/HPGenDecay.lean#L84)

## 5　差分图自伴性及零点定位

取复再生核空间的核向量族 \(v_x\)，其线性包稠密且 \(\langle v_x,v_y\rangle=L(x,y)\)。令 \(\alpha=\|v_0\|^2\)。定义闭子空间

\[
 G=\overline{\operatorname{span}_{\mathbb C}
       \{(v_x-v_y,-i(xv_x-yv_y)):x,y\in\mathbb R\}} . \tag{10}
\]
由 \((x+y)L(x,y)=m(x)+m(y)\)，生成元两两满足对称图关系。又 \(v_y\to0\) 当 \(y\to+\infty\)，第一坐标的像稠密，故 \(G\) 中无非零竖直向量。记该图的算子为 \(A\)。对 \(x=-1,1\) 分别代入生成元，\(I+iA\) 和 \(I-iA\) 的像包含除一个参数外全部核向量的非零倍数。连续性补足稠密性。于是闭对称算子 \(A\) 自伴。

在 \(\Re z\ne0\) 上，图算子束 \((u,Au)\mapsto zu-iAu\) 的逆全纯。写

\[
 R(z)=\langle v_0,(z-iA)^{-1}v_0\rangle,\qquad
 (x-iA)^{-1}v_0=(v_0-v_x)/x\quad(x\in\mathbb R\setminus\{0\}).
\]
于是 \(m(x)=\alpha x-x^2R(x)\)。在右半平面从实轴尾段延拓交叉相乘后的等式

\[
 F'(z)=\big(\alpha z-z^2 R(z)\big)F(z). \tag{11}
\]
若有 \(r\) 重零点，左侧消失阶为 \(r-1\)，右侧至少为 \(r\)，矛盾。偶性排除左半平面的零点。这里没有在待判定的区域预先除以 \(F\)。这一定位先于计重和行列式。

[`Kernel · vec_inner`](../lean/HPGenKernel.lean#L52) · [`Graph · G`](../lean/HPGenGraph.lean#L19) · [`Graph · difference_selfAdjoint`](../lean/HPGenGraph.lean#L181) · [`Zero · pencil_invertible`](../lean/HPGenZero.lean#L138) · [`Zero · graphReadout_real`](../lean/HPGenZero.lean#L203) · [`Xi · centerXi_ne_off_axis`](../lean/HPGenXi.lean#L76) · [`Xi · zeta_critical_all`](../lean/HPGenXi.lean#L107)

## 6　边界质量与原子守恒

令 \(P_t\) 为 \(A\) 在频率 \(t\) 的本征空间投影。Abel 算子 \(\epsilon(\epsilon+it-iA)^{-1}\) 在该空间上等于恒等算子，在其正交补上强收敛到零。后者先在 \(A-tI\) 的像上验证，再用压缩界推广到闭包。由 (11) 的对数导数留数，对 \(t\ne0\) 有

\[
 w(t):=\Re\lim_{\epsilon\downarrow0}\epsilon R(\epsilon+it)
     =\|P_t v_0\|^2
     =\frac{\operatorname{ord}_{it}F}{t^2}
     =\frac{\operatorname{ord}_{1/2+it}\zeta}{t^2}. \tag{12}
\]
\(F(0)>0\)，原图没有零本征值。若本征向量垂直于 \(v_0\)，则由图对称性测试 (10) 中含 \(v_0\) 的生成元，该向量垂直于全部 \(v_x\)。因此原图每个本征空间至多一维。式 (12) 中的重数首先由带标记向量的质量承载。

[`Atom · abel_strong`](../lean/HPGenAtom.lean#L117) · [`Atom · readoutMass_projection`](../lean/HPGenAtom.lean#L131) · [`Residue · readoutMass_eq`](../lean/HPGenResidue.lean#L116) · [`Order · line_order`](../lean/HPGenOrder.lean#L38) · [`Atom · pole_detected`](../lean/HPGenAtom.lean#L142) · [`Atom · graph_zero_not_eigen`](../lean/HPGenAtom.lean#L197)

**无剩余质量。** 令 \(W_+=\sum_{t>0}w(t)\)。对称性和 Bessel 不等式给 \(2W_+\le\alpha\)。在圆盘 \(|z|\le r\) 内，令 \(S_r\) 为全部满足 \(F(it)=0,\ |t|\le r\) 的实数 \(t\) 构成的有限集。取

\[
 H_r(z)=\frac{\alpha z-F'(z)/F(z)}{z^2}
                 -\sum_{t\in S_r}\frac{w(t)}{z-it}.
\]
由 (12) 盘上所有非零极点均可去，包含圆周上的极点。在原点分子为零，其导数由 \(\alpha-m(x)/x=\alpha-\|v_x\|^2\to0\) 得到零值。由预解范数界和偶性知 \(|\Re z|\,|H_r(z)|\le2\alpha\) 于虚轴外成立。沿圆周 \(|z^2+r^2|=2r|\Re z|\)。对 \((z^2+r^2)H_r(z)\) 用最大模原理，得

\[
 |H_r(x)|\le 4\alpha/r,\qquad
 \alpha-\|v_x\|^2\le 2W_++4\alpha x/r\qquad(0<x<r).
\]
先固定 \(x\) 令 \(r\to\infty\)，再令 \(x\to\infty\)。由第 4 节的衰减界及 Bessel 上界，

\[
 2\sum_{t>0}w(t)=\alpha . \tag{13}
\]
因此 \(v_0\) 在原子向量 \(P_t v_0\) 的闭线性包中。这个闭空间在每个实参预解 \((x-iA)^{-1},\ x\ne0\) 下不变，由第 5 节的预解公式还包含全部 \(v_x\)，故等于整个原图空间。

[`ConserveRegular · circle_bound`](../lean/HPGenConserveRegular.lean#L50) · [`Conserve · rest_regular`](../lean/HPGenConserve.lean#L44) · [`Conserve · finite_cover_ineq`](../lean/HPGenConserve.lean#L96) · [`Conserve · conservation`](../lean/HPGenConserve.lean#L130) · [`Conserve · Axis.eigenvectors_total`](../lean/HPGenConserve.lean#L154)

## 7　由整数层恢复几何重数

用全体正实频率作指标，不预置零点表。令

\[
 n(t)=\lfloor t^2w(t)\rfloor,\quad
 \mathcal I=\{(t,j,\varepsilon):t>0,\ 0\le j<n(t),\ j\in\mathbb N,\
                    \varepsilon\in\{-1,1\}\},\quad
 b_{(t,j,\varepsilon)}=\varepsilon t .
\]
式 (12) 保证取整精确。令 \(B\) 为 \(\ell^2(\mathcal I)\) 上的最大对角乘法算子，

\[
 \operatorname{dom}B=\{u:(b_j u_j)_j\in\ell^2(\mathcal I)\},
 \qquad(Bu)_j=b_j u_j .
\]
有限支撑向量在定义域中且稠密。单坐标测试迫使伴随定义域上的每个向量也属于上述定义域，伴随作用相同。频率为 \(t\ne0\) 的本征空间由恰好 \(n(|t|)\) 个坐标组成。频率为零时本征空间为零。以 \(\kappa_j=1/b_j\) 作对角乘子 \(K\)，有

\[
 \sum_j|\kappa_j|^2=2\sum_{t>0}\frac{n(t)}{t^2}=\alpha,\quad
 BK=I,\quad KB|_{\operatorname{dom}B}=I|_{\operatorname{dom}B}.
\]
平方可和给出有界性和有限秩逼近，故 \(K\) 为紧自伴 Hilbert–Schmidt 算子。原图 \(A\) 与计重算子 \(B\) 的空间不同。证明没有假定零点单重，也没有断言 \(A,B\) 酉等价。

[`Layers · count`](../lean/HPGenLayers.lean#L15) · [`ReadDet · recovered_layers`](../lean/HPGenReadDet.lean#L28) · [`Counted · B_selfAdjoint`](../lean/HPGenCounted.lean#L230) · [`Counted · actual_inverse`](../lean/HPGenCounted.lean#L261) · [`Rank · actual_rank`](../lean/HPGenRank.lean#L98) · [`Probe · blockFinite`](../lean/independent/Probe.lean#L25)

## 8　正则化行列式和全平面识别

由 (13) 和原子的正负配对，对 \(x>0\) 有

\[
 R(x)=\sum_{t>0}\frac{2x w(t)}{x^2+t^2},\qquad
 \frac{F'(x)}{F(x)}=\alpha x-x^2 R(x)=
           \sum_{t>0}\frac{2x n(t)}{x^2+t^2}.
\]
右端是整乘积 \(D(x)=\prod_{t>0}(1+x^2/t^2)^{n(t)}\) 的对数导数。由 (13) 得局部一致收敛。先在原点附近取上述等式，结合 \(D(0)=1\)、\(F(0)\ne0\)，用解析唯一性推出 \(D(z)=F(z)/F(0)\) 于全平面。对正则因子 \(\operatorname{reg}(u)=(1-u)e^u\)，有 \(|\operatorname{reg}(u)-1|\le3|u|^2\) 当 \(|u|\le1\)。因此可按正负号合并

\[
 \det{}_2(I-zK)=\prod_j\operatorname{reg}(z\kappa_j)
  =D(iz)=\frac{F(iz)}{F(0)}=\frac{\xi(1/2+iz)}{\xi(1/2)} . \tag{14}
\]
Lean 的 `HasProd` 与 `diagonalDet` 在给定对角基上陈述 (14)，证明范围限于这项谱乘积。紧算子 \(zK\) 的 Fredholm 二择一给 \(I-zK\) 不可逆当且仅当 \(zK\) 有非零不动向量。用双侧逆将其转成 \(By=zy\) 的域内方程，零频率也包含在内。若 \(I-zK\) 可逆，则 \(K(I-zK)^{-1}\) 是 \(B-zI\) 的有界逆。这给出 (1) 并排除额外谱。

[`Parseval · expand_of_total`](../lean/HPGenParseval.lean#L156) · [`Layers · reg_bound`](../lean/HPGenLayers.lean#L30) · [`ReadDet · graph_determinant`](../lean/HPGenReadDet.lean#L34) · [`Conserve · Axis.det₂_full`](../lean/HPGenConserve.lean#L149) · [`Pencil · exactInverse`](../lean/HPGenPencil.lean#L91) · [`Fredholm · pencil_fredholm`](../lean/HPGenFredholm.lean#L11) · [`Fredholm · ExactInverse.full`](../lean/HPGenFredholm.lean#L71) · [`Probe · inverseUnique`](../lean/independent/Probe.lean#L42)

## 9　输入、识别和依赖的边界

**算术读入。** 最终主定理使用 `xiL`。另一个下游证明用 \(F_q(x)=\Re(W(|x|)Q(|x|/2))\)，从实导数与 (9) 的商重建 \(L_q\)，在 \(x=-y\) 取去心极限。由 (7)、偶性与连续性得 \(L_q=L\)。因此全谱实现可等价地从整数源、积分、Gamma 因子和极限读入。核的正性证明仍通过上游定理。该构造使用精确的无限数据，没有给出浮点恢复算法。

[`Arithmetic · arithmeticB`](../lean/independent/Arithmetic.lean#L18) · [`Arithmetic · sourceL_eq`](../lean/independent/Arithmetic.lean#L38) · [`Arithmetic · sourceModel`](../lean/independent/Arithmetic.lean#L67)

**算术输入的强度。** 对任意 \(\Re s>0\)，若 \(Q(s)=0\)，则非零的平方可积指数函数 \(e^{-\bar s t}\) 垂直所有 \(R_a q\)，与 (6) 矛盾。因此 (6) 和 (7) 连同函数方程本身已足以定位零点。这个短证明在独立检查模块中实现。第 5 节给出经过 Gram 和预解的另一条路径。两者共享同一强算术界。行列式和重数定理说明如何实现并核验全部谱信息，不能充当早期定位步骤的独立前提。

[`Early · viaDensity`](../lean/independent/Early.lean#L75) · [`Early · early`](../lean/independent/Early.lean#L106) · [`Probe · viaGram`](../lean/independent/Probe.lean#L16) · [`Probe · projection`](../lean/independent/Probe.lean#L10)
