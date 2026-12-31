# HPGen 的 Lean 复现指南

[English](REPRODUCE.en.md) · [原组装定理](lean/GlnAssembly.lean) · [手稿定理](lean/independent/Release.lean) · [本次类型与公理检查](reproduction/records/release-check/Check.log) · [原内核重放](reproduction/records/reviewed-kernel.log)

## 一　复现对象

原工程的入口是 `HPGen.Gln.assembled : HPGen.Conclusion`。它把已经证明的 `GaussianFoundations.Join.weilBound ℚ` 交给 `HPGen.Gln.actualComplete`。原内核重放以此为根，覆盖 **647 个模块**。[完整命题](lean/HPGenComplete.lean) 包含实轴核、计重自伴算子、紧逆和正则化对角乘积。

手稿还使用 `HPRelease.integerSource`。这个下游声明导入 [Arithmetic](lean/independent/Arithmetic.lean) 与 [Probe](lean/independent/Probe.lean)，借双侧逆的唯一性合并结论，并记录各特征空间的有限维性。命题没有剩余前提。输入涉及整数计数函数、Laplace 积分、Gamma 因子与实轴运算。核的识别和正性的证明使用已有工程。下游文件在原 647 个模块的重放范围之外，另有 Lean 检查。

## 二　先做离线源码核验

在本文所在目录执行以下命令。使用 Python 3.9 或更高版本，命令中的 `python` 指所选解释器。驱动程序只使用标准库，不下载任何依赖。

```sh
python reproduction/reproduce.py verify
python reproduction/reproduce.py prepare --work ../hp-work
python -B reproduction/test_reproduce.py
```

第一条命令逐一验证 586 个原始 Git blob，在内存中逐块检查上下文并应用 72 份兼容改动，再核对全部 647 份生效源码的 SHA-256 及 `GlnAssembly` 的传递导入闭包。第二条命令把源码写入 `../hp-work/src`。请在发布目录之外指定路径较短、独占且为空或尚不存在的工作目录。脚本也可复用自己标记过的工作目录。第三条命令用模拟编译器测试依赖调度、断点续编、拒绝被篡改的补丁上下文及编译对象。这些测试不检查 Lean 证明。

[上游来源说明](reproduction/upstream/README.md) 列出按 Apache 2.0 授权的 [gln 版本](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)。本包附有 [586 份原始文件](reproduction/upstream/gln-586.zip)、[许可证](reproduction/upstream/LICENSE)、[独立补丁](reproduction/upstream/gln-4.36.patch)、[提交与导入清单](reproduction/upstream/closure.json) 和 [逐文件改动摘要](reproduction/upstream/gln-4.36.json)。如要与自己的上游源码树核对，在任一命令中加 `--gln PATH_TO_CHECKOUT`。请禁用 Git 换行转换并检出提交 `9924a353b78b2920c20fdf585ae0e302d6206451`。驱动程序只读该目录。解压本包时同样要保持原始字节，转换换行会使哈希失配。

## 三　准备底层工具链

- 使用原生 Lean 4.36.0 可执行文件，提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。将实际可执行文件的路径传给 `--lean`。
- 将可信的预编译 Lake 包目录传给 `--packages`。该目录的直接子目录应含 [base-lock.json](reproduction/base-lock.json) 所列九个 Git 检出，其中 Mathlib 为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从各包下的 `.lake/build/lib/lean` 读取产物。`Cli` 仍需核对 Git 版本。原环境没有它的编译目录，脚本也允许缺少该目录。版本检查需要 Git。
- 附带的 [Lake 工程](reproduction/base/lakefile.toml) 和 [清单](reproduction/base/lake-manifest.json) 只用于搭建基础库。如需单独构建，可复制该目录到可写位置，从本地镜像把固定版本的各包检出到其 `.lake/packages` 下，用指定工具链和自己的离线或国内镜像配置在复制后的目录执行 `lake build Mathlib`。请保留清单版本。之后把相应 `.lake/packages` 作为下方参数。也可直接复用可信的已构建环境。本包不附带 Lean 可执行文件或 Mathlib 缓存。
- 脚本核对 Lean 版本、各包 Git HEAD 以及编译库目录。基础库工作树和产物的一致性属于信任边界。希望独立核验时，请自行从干净的检出重新构建基础库。

## 四　构建与检查

以下 shell 示例使用复核者指定的路径。执行前请替换两个示例路径。

```sh
LEAN=/opt/lean-4.36.0/bin/lean
PKGS=/work/hpgen_base/.lake/packages
run_hp() {
  python reproduction/reproduce.py "$@" --lean "$LEAN" --packages "$PKGS" --work ../hp-work
}
run_hp base
run_hp build
run_hp check
run_hp audit
run_hp replay
```

PowerShell 可使用参数数组。以下 `all` 会依次构建工程、运行含手稿定理的扩展审查，再重放原组装定理。

```powershell
$hpOptions = @('--lean','C:/lean/bin/lean.exe','--packages','C:/hpbase/.lake/packages','--work','C:/hpwork')
python reproduction/reproduce.py base @hpOptions
python reproduction/reproduce.py all @hpOptions
```

| 命令 | 检查内容 |
|---|---|
| `base` | 检查 Lean、九个包的提交和基础库路径。 |
| `build` | 按依赖顺序编译 647 个模块。默认逐个模块编译，每个 Lean 进程使用两个线程。内存充足时可指定 `--jobs N` 和 `--threads M`。 |
| `check` | 重新编译 Arithmetic、Probe、Release，再运行 [Check.lean](reproduction/Check.lean)，打印四个声明和所用公理。 |
| `audit` | 包含 `check`，另编译 Early、PortChecks、Resolvent，运行 [Trace](lean/independent/Trace.lean) 和 [TraceArithmetic](lean/independent/TraceArithmetic.lean) 两个证明项遍历。 |
| `replay` | 编译 [AuxContracts](reproduction/AuxContracts.lean)，再以指定 Mathlib 为底层，运行 [ReplayReviewed](reproduction/ReplayReviewed.lean)，目标为 GlnAssembly 中的 HPGen.Gln.assembled。 |
| `all` | 顺序执行 `build`、`audit`、`replay`。 |

上游兼容版编译时使用 `-DmaxHeartbeats=600000`，HPGen 使用 `-DautoImplicit=false -DwarningAsError=true`。失败时返回非零退出码，日志位于 `WORK/logs/`。完成的模块有独立记录，包含源码、基础库版本清单、依赖产物摘要及输出哈希。中断后可重新执行构建。若更换基础库产物，请改用新工作目录。不同系统新构建的对象可能有不同字节，后续检查使用本次构建生成的 `WORK/built.json`。

## 五　分清两次核验的证据范围

**本次发布检查。** 若已有逐字节相同的参照对象，在新工作目录执行 `check`、`audit` 或 `replay` 时可以加 `--lib PATH_TO_REFERENCE_LIB`。该选项逐一比对 [objects.json](reproduction/records/objects.json) 中的 647 份对象哈希，参照库只读。本包不带预编译证明库。本次发布使用该方式执行了 `check`，重新编译三个下游文件并导入核对。[本次日志](reproduction/records/release-check/Check.log) 记录了 `HPGen.Gln.assembled`、`HPIndependent.sourceModel`、`HPIndependent.projection` 和 `HPRelease.integerSource`，各自的公理列表只有 `propext`、`Classical.choice`、`Quot.sound`。

**原工程重放。** [原构建状态](reproduction/records/status.json) 和 [内核日志](reproduction/records/reviewed-kernel.log) 覆盖原 647 个模块。重放审查了 28,618 个不同的声明，按 Lean 规则跳过 26 个 unsafe 或 partial 辅助条目。原依赖审查未发现目标证明使用这些条目。两个触发告警的辅助命题经独立写出的类型契约核验，同一类型的一对同名等式证明也分别通过重放。最终遍历到 117,028 个声明。关键接受行是 `Kernel replay accepted HPGen.Gln.assembled`。本次发布检查未重新进行整库构建和全部重放。

**如何解读。** [Trace.log](reproduction/records/Trace.log) 与 [TraceArithmetic.log](reproduction/records/TraceArithmetic.log) 区分了定义及其识别证明。[reviewed.json](reproduction/records/reviewed.json) 记录了告警复核。声明数对应指定版本。遍历检验具体常量依赖，无法分类所有与 RH 数学等价的命题。`HPIndependent.early` 已从上游算术输入经平移稠密性推出 RH，因此不应声称仅凭最终算子独立证明了 RH。[兼容改动表](reproduction/records/patches.tsv) 列出了移植情况。原重放针对指定的 Lean 4.36.0 版本，没有逐一认证原始工具链下每个隐式参数的展开结果都相同。

