# 从算术容量界到黎曼 ζ 函数的计重自伴谱实现与正则化行列式

**From Arithmetic Capacity Bounds to a Multiplicity-Preserving Self-Adjoint Spectral Realization of the Riemann Zeta Function and Its Regularized Determinant**

GramTraceLab · HPGen · 1.0 · 2026-12-31 · Lean 4.36.0

**主要创新**　从算术容量界出发，在 Lean 中构造计重自伴算子 $B$，把黎曼 $\zeta$ 函数非平凡零点的解析重数恢复为特征空间维数。对同一个紧逆 $K=B^{-1}$，证明全平面正则化行列式恒等式

$$
\det\nolimits_2(I-zK)=\frac{\xi(\tfrac12+iz)}{\xi(\tfrac12)},\qquad z\in\mathbb C .
$$

> **研究边界**　我们尚未完成对算术机制的完整谱解释。证明依赖 gln 的算术容量界，由此得到的平移稠密性已经足以推出 RH。算术动力学本身为何能排除临界线外的零点，仍有待解释。我们不主张独立证明了 RH。

**Main contribution**　Starting from an arithmetic capacity bound, we construct a self-adjoint operator in Lean whose eigenspace dimensions recover the analytic multiplicities of the nontrivial zeta zeros. The same compact inverse realizes the regularized determinant identity above on the entire complex plane.

> **Scope**　A full spectral explanation of the underlying arithmetic mechanism remains open in this work. The translation density obtained from the gln capacity bound already implies RH. We have yet to explain how the arithmetic dynamics alone exclude off-line zeros. We claim no independent proof of RH.

| 内容 · Contents | 中文 | English |
|---|---|---|
| 研究手稿 · Manuscript | [PDF](manuscripts/HPGen-zh.pdf) · [LaTeX](manuscripts/HPGen-zh.tex) | [PDF](manuscripts/HPGen-en.pdf) · [LaTeX](manuscripts/HPGen-en.tex) |
| 证明及代码对照 · Proof and Lean map | [中文](docs/proof-map.zh.md) | [English](docs/proof-map.en.md) |
| Vo 与 Henriksson · Comparisons | [中文](docs/comparison.zh.md) | [English](docs/comparison.en.md) |
| 复现指南 · Reproduction | [中文](REPRODUCE.zh.md) | [English](REPRODUCE.en.md) |

## 研究结论

从半轴整数计数函数和完成因子恢复实轴核。利用已证明的算术容量界，建立右平移稠密性与反射 Gram 正性。原图算子 A 的标记预解矩阵元记录谱质量。由质量恢复整数重数，构造具有该几何重数的自伴算子 B，并对同一个紧逆 K 证明全平面零点识别与指定对角基上的正则化行列式恒等式。

- [原组装入口](lean/GlnAssembly.lean#L8)和[原结论](lean/HPGenComplete.lean#L18)中没有尚待证明的 RH 参数。上游算术界经稠密性已能推出 RH。[直接推论](lean/independent/Early.lean#L106)说明依赖顺序。
- [手稿入口](lean/independent/Release.lean#L49)合并了整数源、有限维特征空间、双侧逆及同一见证的乘积与全谱。原图的质量和计重算子的维数分别见正文第 5、6 节。
- [原 647 模块重放](reproduction/records/reviewed-kernel.log)与[本轮下游检查](reproduction/records/release-check/Check.log)是两份证据。本轮按清单复核了 647 份源码和 647 份原始编译对象，重新编译 Arithmetic、Probe、Release。未重跑全库编译和原内核重放。
- 正文第 8 至 11 节与 [Vo](https://github.com/minhtuev/hilbert-polya-lean/releases/tag/v3.0.0)、[Henriksson](https://hexagonmath.org/2612.10500v1) 比较。三套输入的转化、采样正性定理、单层酉对应、迹及行列式换算是纸笔比较，未纳入 Lean。未独立重建同行工程。不主张首创或独立于上游算术输入的 RH 证明。独立机制研究已冻结。

## 快速核验 · Quick verification

```sh
python -B verify_release.py
python -B reproduction/test_reproduce.py
```

使用 Python 3.9 以上版本，标准库即可。第一条命令核对包内文件、下游检查清单、原始上游源码、兼容补丁和有效源码，随后运行[数值检查](reproduction/compare_models.py)。前 3 项比较四个实参数上的截断算术数据，后 4 项使用人为指定的有限谱。数值记录在[这里](evidence/comparison-check.txt)。第二条命令测试复现驱动。若要实际编译 Lean，请按复现指南准备已锁定的底层环境。本包包含所需的 gln 源码闭包及许可证，不包含 Lean、Mathlib 二进制或原始编译缓存。

Python 3.9 or newer suffices for the two commands above. The first verifies the package digests, the downstream check record, the upstream source archive, the compatibility patch and the effective source tree. It then runs the numerical checks. The first three use truncated arithmetic inputs at four real parameters. The last four use a synthetic finite spectrum. The second command tests the driver. For Lean compilation, follow the reproduction guide. The package includes the required gln source closure and its license. It omits Lean binaries, prebuilt Mathlib and compiled object caches.

## Research scope

The construction starts from an integer counting source and a completion factor. An upstream arithmetic theorem establishes translation density and hence reflection Gram positivity. The marked resolvent of the original graph A encodes spectral weights. The self-adjoint operator B has the recovered geometric multiplicities. The [manuscript theorem](lean/independent/Release.lean#L49) identifies a common compact inverse K for the whole-plane spectral test and the regularized diagonal product.

The [original replay](reproduction/records/reviewed-kernel.log) covers 647 modules. The [new downstream check](reproduction/records/release-check/Check.log) separately covers the arithmetic presentation and common inverse. All original source and object hashes matched the reference manifest. Arithmetic, Probe and Release were recompiled. We did not repeat the full build or kernel replay. The earlier density result already suffices to [deduce RH](lean/independent/Early.lean#L106).

Sections 8–11 compare Vo and Henriksson. The common Gram transform, sampling theorem, single-layer unitary identification and trace and determinant identities are mathematical arguments outside the Lean proof. We have not rebuilt either external project. No priority claim or independent derivation of RH from intrinsic dynamics is made.

## 生成论文 · Typesetting

在 manuscripts 目录内，使用安装有 Fandol、TeX Gyre、CTeX 与 XeLaTeX 的 TeX Live 执行下列命令。两份源文件互不依赖。  
Run in manuscripts with TeX Live, XeLaTeX, CTeX, Fandol and TeX Gyre installed. The sources are standalone.

```sh
latexmk -xelatex -halt-on-error HPGen-zh.tex
latexmk -xelatex -halt-on-error HPGen-en.tex
```

[上游来源和许可 · Upstream provenance](reproduction/upstream/README.md) · [核验清单 · SHA-256](SHA256SUMS)

文件摘要可检测传输差异，不构成签名。原作者及机构署名沿用工程标识 GramTraceLab，未指定个人作者。  
Checksums detect changes in transit and are unsigned. The manuscript retains the project name GramTraceLab with no personal author attribution.

