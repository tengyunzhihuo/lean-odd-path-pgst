# 奇数路径上的近乎完美量子态传输

[English](README.md) · [最终定理](OddChain.lean#L1160) · [英文证明](Proof-outline.md) · [验证记录](Verification.txt)

固定一条奇数节点的路径，能否只靠等待，让量子态从一端传到另一端的概率任意接近 1？当两端边权为同一个实超越数、内部边权均为 1 时，答案是肯定的。

## Lean 检查了什么

设 $n\ge 3$ 为奇数，$A$ 为路径的加权邻接矩阵，对角元全为零。首尾两条边取同一实超越数 $a$，其余边权为 1。任给 $\varepsilon>0$，存在 $t>0$ 使

$$
\left|\left(e^{-itA}\right)_{n-1,0}\right|>1-\varepsilon.
$$

[OddPath.odd_order_pgst](OddChain.lean#L1160) 直接写出了每个矩阵元素。边权固定，所需时间可以随误差变化。结论没有给出等待时间的上界，也不保证能在某个时刻实现精确传输。

## 与已有工作的关系

[Ballif 等人](https://arxiv.org/html/2609.16549v1#S4) 在第 4 节提出了该问题。[Zixuan He 的预印本](https://worldresearchstate.com/research/papers/WRS-P001382/v/1/) 在定理 1 中证明了更强的结论，内部边权可取镜像对称的非零实代数数。该文用形式幂级数与伽罗瓦共轭处理特征值。

本项目聚焦于内部边权均为 1 的情况。每选定一个目标特征值，就构造一个非阿基米德赋值，再用链上递推将这一对正负特征值与其他频率区分开，最后证明所需相位可以同时逼近。我们不主张定理或形式化的首创权。

## 如何复现

安装 [elan](https://github.com/leanprover/elan) 和 Git，在仓库根目录运行以下命令。首次执行会下载指定版本的 Lean 4.22.0 和 mathlib 缓存。

~~~sh
lake exe cache get
lake env lean -t0 -DwarningAsError=true -j4 OddChain.lean
~~~

正常退出码为 0。两条定理都只依赖标准公理 propext、Classical.choice 和 Quot.sound。[自动检查](.github/workflows/verify.yml) 会核对两条公理报告。

## 署名及生成过程

项目由 [tengyunzhihuo](https://github.com/tengyunzhihuo) 发布，采用 [MIT 许可](LICENSE)。用户选题并要求复核、形式化和检索已有工作。OpenAI Codex 在用户指导下推导证明、生成代码与文档并执行验证。完成本地证明后的检索中发现了 He 的早期预印本。Lean 能检查形式化命题的证明，读者仍需核对命题与原题是否对应。本项目未经同行评审。
