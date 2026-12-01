# 四行环面网格的填充色数

**王嘉昊（Wang Jia Hao）** · [中文论文](pdf/paper-zh.pdf) · [英文论文](pdf/paper-en.pdf) · [Lean 形式证明](lean/) · [English](README.md) · [版本下载](https://github.com/Yanxxzz/four-row-torus-packing/releases/tag/v1.2.0)

[下载完整投稿材料](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-submission-v1.2.0.zip) · [文件用途、arXiv 填报与论文导读](submission/README.md)

在四行、$q$ 列的格子中填正整数，上下相接，左右也相接。如果两格都填 $i$，那么沿网格从一格走到另一格至少需要 $i+1$ 步。这篇论文确定了每个列数 $q\ge3$ 所需的最小数字上限 $f(q)$。

| $q\ge31$ 的列数 | $f(q)$ |
|---|---:|
| 奇数 | 11 |
| 16 的倍数 | 9 |
| 其余偶数 | 10 |

周期律最早从 31 列开始，最小周期为 16。论文表 1 列出 3 至 30 列的全部精确值。**全体列数的最大上限为 14，仅在 11 列时取得。**

九色填法存在当且仅当 $q\in\{3,4,8\}$ 或 $16\mid q$。仅用整除性判断存在性的最早起点为九列。在三个小周长处，带标号填法数依次为 2,721,600、2,911,680、2,304。附录 B 由列掩码、容量及三个列号之间的奇偶关系推出四种局部图案。[附录 B](manuscript/cores-zh.tex) · [逐表复算](verification/window_structure.py)

![四行十一列的最优填法，第 2 行第 9 列（从零计数）为数字 14。](figures/width-11.png)

图中矩阵给出 14 的上界。第 3.2 节证明，只允许使用数字 1 至 13 时，两种可能的首色布局都至多覆盖 43 格，而环面共有 44 格。

## 用 Lean 核验

在安装 Lean 4.19.0 的环境中，从仓库根目录执行以下三行。第一条进入证明项目，第二条从源码核验整篇论文的定理，第三条列出各定理的公理依赖。证明涵盖所有列数的分类、最小最终周期及起点、二十列窗口、九色填法的两种计数和固定模板中第十色的最少用量。[定理与论文对照](lean/README.md) · [逐项核验记录](lean/audit.txt)

~~~sh
cd lean
lake build
lake env lean Audit.lean
~~~

| 论文位置 | 已形式化的结论 |
|---|---|
| 定理 1.1 | 每个 $q\ge3$ 的精确值，最小最终周期 16，最早起点 31。[完整分类](lean/Paper.lean) |
| 引理 2.1 | 核验有限个拼接处即可把构造延长任意多个周期。[拼接引理](lean/Paper/Seam.lean) |
| 引理 4.1 | 二十列窗口的中央八列恰有一个 9。两个十九列反例给出左右边界。[窗口及反例](lean/FourRow.lean) |
| 附录 B | 八列开条带的每个八色填法在行对称和列序反转下都含四种七列图案之一。[七列图案](lean/Paper/StripMotif.lean) |
| 定理 4.2 | 圆柱上的 9 每隔八列出现在对面一行。对 $q\ge10$，环面有九色填法当且仅当 $16\mid q$。[圆柱](lean/Recheck/Cylinder.lean) · [环面](lean/Recheck/Nine.lean) |
| 定理 4.3 | 在 $q=16s$ 处有 $8(64+16\cdot4^s)$ 个带标号的九色填法，每个填法的前三个色类确定唯一平移模板。[计数](lean/Paper/AllNine.lean) · [模板唯一性](lean/Paper/Rigidity.lean) |
| 第 4.1 节末与定理 4.3 | 九色填法存在的全部周长、最优起点 9、所有周长的带标号计数，以及任意双向无限九色填法的首色棋盘格。[全周长定理](lean/Paper.lean) · [小周长计数](lean/Paper/SmallValues.lean) · [无限圆柱](lean/Paper/CylinderChecker.lean) |
| 定理 5.1 | 奇数 $q\ge11$ 时十色不足。奇数 $q\ge25$ 时恰需十一色。[奇数列障碍](lean/Paper/Odd.lean) |
| 引理 A.1 | 固定模板的九色补全中，每四个连续空位对至少含一个 9。[四对空位](lean/Paper/SingleTen.lean) |
| 定理 A.2 | 设 $4\mid q$ 且 $q\ge12$。固定模板在 $q=16s$ 时有 $64+16\cdot4^s$ 个九色补全，其余列数为零。若 $q\ge16$，颜色 10 的最少用量在 $16\mid q$ 时为零，其余为二。[补全计数](lean/Paper/Fixed.lean) · [最少用量](lean/Paper/Defect.lean) |

十色障碍在 Lean 中由整数权重证书证明，九色计数由十六列块的穷尽分类推出。原文转移图的轨道数和矩阵迹另附复算程序。部分有限枚举使用 `native_decide`，其公理依赖中列有 `Lean.ofReduceBool`。[整数证书](lean/Paper/WeightedData.lean) · [十六列块](lean/Paper/BlockGraph.lean) · [逐项核验记录](lean/audit.txt)

## 复算

在仓库根目录运行以下命令。第一条打印图中的矩阵，第二条按图距离逐格检查 3 至 256 列的构造，第三条重建 11 列与 23 列证明中的轨道和容量数表。三项均使用 Python 3.10 或以上版本的标准库。

~~~sh
python -B verification/calculator.py 11 --show
python -B verification/audit_witnesses.py --style manuscript/fourrow.sty
python -B verification/audit_profiles.py
~~~

要重新验证十一列的上下界，运行 `python -B verification/calculator.py 11 --solve`。程序检查十四色构造，再重算十三色容量证书。对其他列数，`--solve` 对较小的颜色上限执行穷举，可能耗时。运行 `python -B verification/window_structure.py` 可逐项核对附录 B 的数表，`python -B verification/small_nine_classes.py` 则给出三至九列的带标号填法数。[窗口数表](verification/window-structure.txt) · [小周长计数](verification/small-nine-counts.txt)

奇数列障碍、九列转移图、30 列例外和独立 SAT 检验各有独立程序与运行记录。英文首页的表格给出逐项命令和相应的预期输出。[复算索引](README.md#reproduce-a-result) · [全部程序与运行记录](verification/)

在 `manuscript/` 中，用 XeLaTeX 编译 `paper-zh.tex`，用 pdfLaTeX 编译 `paper-en.tex`。参考文献、数表和示意图均包含在源文件中。[LaTeX 源码](manuscript/) · [引用信息](CITATION.cff)
