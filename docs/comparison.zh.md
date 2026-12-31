# 比较附录　三个算术输入与同一计重谱

核对日期为 2026 年 12 月 31 日。[English](comparison.en.md)

本文比较 HPGen、Minh-Tue Vo 的素数 Jacobi 构造和 Adam Henriksson 的素数幂平移构造。三者都区分了单个频率的谱权重与该频率的几何重数。HPGen 的特点在于从整数计数源重建实轴二元核，用图闭包的边界投影恢复整数层数，并在同一个计重算子的紧逆上验证全平面正则化乘积。以下第 2 至 4 节给出数学比较，属于纸笔推论，未随 HPGen 在 Lean 中验证。

## 1　先例及证据范围

| 问题 | Vo，素数 Jacobi 构造 | Henriksson，素数幂平移构造 | HPGen |
|---|---|---|---|
| 直接输入 | von Mangoldt 级数与 Gamma 对数导数的离散采样、差商矩 | 素数幂加权和及连续校正构成的偶函数 \(f\) | 整数计数源的 Laplace 变换与 Gamma 因子，或与之相等的完成函数实轴核 |
| 算术结论从何处进入 | 从上游证明提取单侧素数和区间界，再识别谱 | 由已证 RH 及显式公式证明平移核正性 | 从 gln 的算术界推出源的平移稠密性，再建立反射 Gram 正性 |
| 单层与分层 | Jacobi 算子和秩一种子的交换子平均，用阈值子空间分层 | 平移循环空间和差分向量的秩一平均，用连续截止的极限投影分层 | 再生核空间上的差分图，自伴闭包 \(A\) 的标记投影质量给出 \(B\) 的整数坐标层 |
| 紧算子与读出 | \(K_V=(H_V^2+\tfrac14 I)^{-1}\)、带符号的 \(H_V\) 与紧预解 | 计重生成元 \(H_H\) 及其带权平移迹，还研究有限 Hermitian 矩阵逼近 | \(K=B^{-1}\) 的对角元平方可和，正则化乘积与归一化 \(\xi\) 在全平面相等 |

**Vo。** [v3.0.0 发布页](https://github.com/minhtuev/hilbert-polya-lean/releases/tag/v3.0.0) 记录日期为 12 月 27 日。这里对照第一项 Jacobi 工程。[原始算子](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/PrimeJacobi/CompactOperator.lean#L28-L61) 用矩和带上限的连分式。对正高度 \(\gamma\)，[节点](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/DirectSpectrum/Levels.lean#L83-L91) 为 \(x_\gamma=(1+\gamma^2)^{-1}\)，[种子坐标](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/DirectSpectrum/Data.lean) 的模平方按 \(m_\gamma x_\gamma\) 归一化。记 \(m_\gamma\) 为零点解析重数。对 Jacobi 算子 \(J\) 和平均算子 \(B_V\)，[第 \(j\) 层](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/PrimeJacobi/CompactOperator.lean#L691-L752) 在 \(j\ge2\) 时剔除 \((j-\tfrac12)J-B_V\) 的正特征方向。

[RHBridge.window](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/Applied/RHBridge.lean#L882-L895) 对所有充分小的 \(\varepsilon>0\) 给出任意晚的区间 \([Y,Y^{3/2}]\)，使上游 `Deduction.G` 在其上至多为 \(x^{1/2+9\varepsilon}\)。这和下文的 `primeJacobiG` 是两个函数。[projected_estimate](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/Applied/PrimeEstimateFromRH.lean#L17-L22) 把区间界送入 [both_forms](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/DirectSpectrum/SignedTheorem.lean#L206-L224)，由 [both_from_projected](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/Applied/SignedApplied.lean#L12-L20) 闭合。该证明使用上游 RH 工程中的中间估计。这个估计本身已足以 [推出 RH](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/DirectSpectrum/Levels.lean#L20-L40)。

这里按公开 Lean 源码核对 Vo 的定理及证明路径。带符号的结论使用[带非平凡零点保护条件的定义](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/HilbertPolya/Analytic/WeilExplicitFormula.lean#L752-L762)。预留的紧算子题面仍有 `sorry`，对应的独立证明见 [Solution.lean](https://github.com/minhtuev/hilbert-polya-lean/blob/v3.0.0/Applied/Solution.lean)。[项目说明](https://github.com/minhtuev/hilbert-polya-lean/tree/v3.1.1#1-prime-jacobi-operators) 区分了核心验证、读取预编译库的应用层及论文中第 6 节的行列式逆推。这里不把核心的多内核检查外推到所有上游依赖。

**Henriksson。** [12 月 28 日修订稿](https://hexagonmath.org/pdf/2612.10500v1#page=1) 第 1–3 页从 \(\langle v_s,v_t\rangle=f(t-s)\) 建立平移空间。设 \(h=1/b\)，用向量 \(\tfrac12v_{kh}+b(v_{(k+1)h}-v_{kh})\) 形成的秩一算子作平均。连续截止的强极限在第 \(j\) 层恰保留 \(j\le m_\gamma\) 的频率，令各层作直和得到计重算子。[第 11 页核验范围](https://hexagonmath.org/pdf/2612.10500v1#page=11) 说明 Lean 使用社区版 RH 和 Tau Ceti 第一 Riesz 公式，并说明核验了哪些正性、自伴性、重数及紧预解结果。式 (7) 的 Laplace 推导、一般网格极限和部分逼近估计由作者另作数学论证。

[作者的版本页](https://hexagonmath.org/2612.10500v1) 将 [25721974](https://zenodo.org/records/25721974) 列为 Lean 归档，并指向 [25138062](https://zenodo.org/records/25138062) 作为 12 月 12 日的前身。该文文献 [9] 将后一个编号列在 Artin 除子题名下。第 1 页还追溯到 12 月 8 日的 [文献 6](https://doi.org/10.5281/zenodo.24960806) 中按质量 \(m_\gamma/\gamma^2\) 分层的做法，文献 [15] 已涉及 [\(\xi\) 行列式](https://doi.org/10.5281/zenodo.25441743)。本次读到修订稿与作者书目，未独立核验 Zenodo 包的内容，无法把前身日期当成本版 Lean 包的完成日。两份同行工程均未在本次比较中独立重建。

**HPGen。** 以本地 12 月 31 日的组装记录为准。[组装声明](../lean/GlnAssembly.lean) 取 `GaussianFoundations.Join.weilBound ℚ`，再由 [GlnFacts](../lean/GlnFacts.lean) 和 [HPGenComplete](../lean/HPGenComplete.lean) 接入。原始 `xiL` 使用完成函数。[算术重建](../lean/independent/Arithmetic.lean) 证明整数源和 Gamma 因子给出相等的核，覆盖反对角线。精确无穷输入仍然携带完成函数的解析信息。[Early](../lean/independent/Early.lean) 显示平移稠密性在计重算子出现前已足以决定零点位置。证明使用的是已接入的算术定理，闭合结论没有外给 RH 参数。这里比较的是三种证明的具体输入，未对各个上游界主张逻辑等价。

## 2　算术输入之间的直接换算

写 \(M(a)=\xi'(\tfrac12+a)/\xi(\tfrac12+a)\)，\(L(a,b)=(M(a)+M(b))/(a+b)\)。常数倍归一化不影响对数导数。以下先取实数 \(a,b>\tfrac12\)。记 \(G_V(a)\) 为 Vo 的 `primeJacobiG`。其定义中的素数级数在这里绝对收敛。令 \(s=\tfrac12+a\)，则
\[
 2aG_V(a)=\frac1s+\frac1{s-1}+
 \frac{\psi(s/2)-\log\pi}{2}-\sum_{n\ge2}\Lambda(n)n^{-s}=M(a),
 \qquad L(a,a)=2G_V(a).
\]
其中 \(\psi=\Gamma'/\Gamma\)。Vo 使用 \(a_n=\sqrt{1-1/(n+2)}\)，这些点都在上述范围内。

取 Henriksson 式 (1) 的 \(f\)，其值 \(f(0)=2+\gamma_E-\log(4\pi)\)，\(\gamma_E\) 为 Euler 常数。令 \(F(a)=\int_0^\infty e^{-at}f(t)\,dt\)。[原文第 3 页式 (7) 之后的变换等式](https://hexagonmath.org/pdf/2612.10500v1#page=3) 给出
\[
 M(a)=af(0)+(\tfrac14-a^2)F(a).
\]
在非负半轴定义实符号测度 \(\eta_a=\delta_0+(\tfrac12-a)e^{-at}\,dt\)。于是
\[
 \boxed{ L(a,b)=\iint f(t-u)\,d\eta_a(t)\,d\eta_b(u). }                  \tag{C1}
\]
事实上 \(f\) 为偶函数，且原始算术表达式给出 \(|f(t)|\ll (1+|t|^2)e^{|t|/2}\)。把双重指数积分按 \(t\ge u\) 和 \(t<u\) 分开，得到 \((F(a)+F(b))/(a+b)\)。加上含原点的三项即得 (C1)。本式在所写范围仅用算术表达式及绝对收敛，未使用零点位置或正性。

**正性可以反向传递。** 若全部平移 Gram 为正半定，截断并用离散测度逼近即得 (C1) 的正性。反向假设 \(L\) 在 \((1/2,\infty)\) 上正半定。由 \(M(\tfrac12)=f(0)/2\) 和 \(M\) 的正则性，\(F(a)\) 在 \(a\downarrow\tfrac12\) 有有限极限。故在 (C1) 中取此极限，可把 \(\delta_0\) 加入测度族并保持正半定性。此处只对 Gram 元素取极限。由线性组合，所有密度 \(e^{-at}\) 的 Gram 也正半定。取 \(a=2+n\)，\(n\ge0\)，这些密度的线性张成在 \(L^1([0,\infty),e^t dt)\) 中稠密，因为 \(x=e^{-t}\) 将 \(e^{-2t}p(e^{-t})\) 的该范数化为 \(\int_0^1|p(x)|dx\)。由上面的增长界，积分型在此范数下连续。用非负半轴上的短区间平均逼近任意有限组点质量，再由连续性及共同平移得到 \(f\) 在实轴上全部平移 Gram 的正性。

## 3　单层算子的显式对应

现在使用已经识别的实谱及重数。令 \(\Gamma\) 为所有不同的带符号高度，\(c_\gamma=m_\gamma/(\tfrac14+\gamma^2)\)，则 \(0\notin\Gamma\) 且 \(\sum_\gamma c_\gamma<\infty\)。Henriksson 的式 (7) 把第一层表示成 \(\ell^2(\Gamma)\) 中的 \(v_t(\gamma)=\sqrt{c_\gamma}e^{i\gamma t}\)。这些向量张成稠密，因为对正交向量所得绝对收敛的 Fourier 级数取逐频时间平均可恢复每个系数。

令 \(a\in\mathbb R\) 并定义
\[
 V(a)_\gamma=\sqrt{c_\gamma}\frac{\tfrac12-i\gamma}{a-i\gamma}.
\]
当 \(a>1/2\) 时它就是 \(\int v_t\,d\eta_a(t)\)。内积取第二变量线性。对所有实数 \(a,b\) 有
\[
 \langle V(a),V(b)\rangle
 =\sum_{\gamma\in\Gamma}\frac{m_\gamma}{(a+i\gamma)(b-i\gamma)}
 =L(a,b).                                                         \tag{C2}
\]
可由 (C1) 实解析延拓。也可将正负频率配对，利用 \(M(a)=\sum_{\gamma>0}2am_\gamma/(a^2+\gamma^2)\) 和部分分式，最后用连续性覆盖 \(a+b=0\)。后者还给 \(G_V(a)=\sum_{\gamma>0}m_\gamma/(a^2+\gamma^2)\) 在 \(a>1/2\) 的表达。

于是 HPGen 的核向量 \(v(a)\mapsto V(a)\) 保内积。若 \(x\) 垂直这些向量，则将 \(\langle x,V(a)\rangle\) 对 \(a\) 作亚纯延拓。由 Cauchy–Schwarz 及 \(\sum c_\gamma<\infty\)，在避开极点的紧集上级数局部一致收敛。每个 \(i\gamma\) 处留数为零，故 \(x=0\)。映射因此为酉。由 [HPGenGraph](../lean/HPGenGraph.lean#L12-L20) 中差分图的符号，
\[
 -i(aV(a)-bV(b))_\gamma=\gamma(V(a)-V(b))_\gamma .
\]
右边作为序列平方可和。图闭包包含于乘以 \(\gamma\) 的最大自伴图，双方自伴故相等。这里对应的是**单层** \(A\)。其标记向量 \(V(0)\) 的质量正好是 \(m_\gamma/\gamma^2\)，与 [projection_mass](../lean/HPGenAtom.lean) 一致。保留 \(m_\gamma\) 个坐标后，**计重** \(B\) 才对应 Henriksson 的整组生成元，也与 Vo 带符号算子对应。一般的重数空间允许任意酉换基，不声称这里有唯一的计重酉映射。

## 4　紧算子、迹与行列式的归一化

令 \(K=B^{-1}\)，\(D(z)=\det_2(I-zK)\)，其中 HPGen 的 [ExactInverse](../lean/HPGenPencil.lean#L80-L89) 给出对角乘积。把两个紧算子换到同一空间后
\[
 T=K^2(I+K^2/4)^{-1}=(B^2+\tfrac14 I)^{-1}.
\]
\(T\) 是迹类，恰对应 Vo 的 \(K_V\)。由 Henriksson 的式 (6) 和成对乘积有
\[
 \boxed{\quad f(t)=\operatorname{Tr}(T e^{itB}),\qquad
 \det(I-(z^2+\tfrac14)T)=\left(\frac{D(z)}{D(i/2)}\right)^2 .\quad}    \tag{C3}
\]
对每个正高度，\(D\) 中的两个指数因子相消，给出 \((1-z^2/\gamma^2)^{m_\gamma}\)。除以 \(D(i/2)\) 后，每个括号变为 \((\gamma^2-z^2)/(\gamma^2+1/4)\)。\(T\) 将正负频率映到同一个特征值，所以普通行列式中的指数为 \(2m_\gamma\)。平方可和性保证配对和乘积合法。此处 (C3) 是谱识别后的换算，不能据此反推一条独立的零点定位证明。

## 5　适合发表的贡献表述

可以主张本工程给出了**一条具体可复核的联证路线**，包括整数源实轴核的逐点识别、反射 Gram 正性、原图边界谱质量、整数层数恢复，以及同一计重紧逆的全平面正则化乘积。可参阅 [Arithmetic](../lean/independent/Arithmetic.lean)、[Realization](../lean/HPGenResult.lean)、[FullSpectrum](../lean/HPGenFredholm.lean) 和[下游同逆声明](../lean/independent/Release.lean)。

现有证据不支持宣称首次完成 Hilbert–Pólya 的 Lean 谱实现、首次使用素数幂定义算子、首次把原子质量转成几何重数、首次改用 RH 上游估计或首次联系 \(\xi\) 与行列式。对于这些部件的具体组合也不作首创声明。同行项目的独立复现、算术数据到有限精度算法的转换、脱离上游算术界的内生解释，均超出本附录的核验范围。
