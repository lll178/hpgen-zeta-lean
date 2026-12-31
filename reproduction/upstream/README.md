# Upstream source and compatibility record

The upstream authors released [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) under the [Apache License 2.0](LICENSE). The package includes only the 586 original Lean files needed for `GaussianModel.Foundations.Assembly.RiemannHypothesis` and the original license. The root of this revision has no separate NOTICE file. The license applies to the upstream material.

**Changes for Lean 4.36.0.** The HPGen port changes 72 of those 586 files. The archive is unchanged at the file level. [gln-4.36.patch](gln-4.36.patch) is a separate record of the changes. [gln-4.36.json](gln-4.36.json) identifies every modified file and records original, effective and reference object digests. [closure.json](closure.json) lists the pinned revision, Git blob IDs and imports. The reproduction tool only writes the effective source into the user's build directory. If you redistribute a modified source tree, preserve the licensing and change notices required by the upstream license.

The upstream release name, URLs and module names identify provenance. No endorsement or third-party verification of this distribution by the upstream authors is implied.

## 上游来源与改动

[固定版本](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)的许可证是 [Apache 2.0](LICENSE)。压缩包只含 586 份原始 Lean 文件及上游许可证，保留每一份原始文件的字节。该提交根目录没有另附 NOTICE 文件。此许可证适用于上游材料。

**Lean 4.36.0 兼容改动**涉及 72 份文件。压缩包外的补丁保存改动，JSON 清单列出每个改动文件的原始、有效及参照编译对象哈希。复现脚本只向用户的工作目录写入生效源码。如再次分发修改版源码，请保留上游许可证要求的授权及改动声明。上游署名与链接只表明资料来源。
