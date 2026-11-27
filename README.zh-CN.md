# 四行环面网格的填充色数

**王嘉昊（Wang Jia Hao）** · [中文论文](pdf/paper-zh.pdf) · [英文论文](pdf/paper-en.pdf) · [English](README.md) · [版本下载](https://github.com/Yanxxzz/four-row-torus-packing/releases/tag/v1.0.0)

在四行、$q$ 列的格子中填正整数，上下相接，左右也相接。如果两格都填 $i$，那么沿网格从一格走到另一格至少需要 $i+1$ 步。这篇论文确定了每个列数 $q\ge3$ 所需的最小数字上限 $f(q)$。

| $q\ge31$ 的列数 | $f(q)$ |
|---|---:|
| 奇数 | 11 |
| 16 的倍数 | 9 |
| 其余偶数 | 10 |

周期律最早从 31 列开始，最小周期为 16。论文表 1 列出 3 至 30 列的全部精确值。**全体列数的最大上限为 14，仅在 11 列时取得。**

![四行十一列的最优填法，第 2 行第 9 列（从零计数）为数字 14。](figures/width-11.png)

图中矩阵给出 14 的上界。第 3.2 节证明，只允许使用数字 1 至 13 时，两种可能的首色布局都至多覆盖 43 格，而环面共有 44 格。

## 复算

在仓库根目录运行以下命令。第一条打印图中的矩阵，第二条按图距离逐格检查 3 至 256 列的构造，第三条重建 11 列与 23 列证明中的轨道和容量数表。三项均使用 Python 3.10 或以上版本的标准库。

~~~sh
python -B verification/calculator.py 11 --show
python -B verification/audit_witnesses.py --style manuscript/fourrow.sty
python -B verification/audit_profiles.py
~~~

奇数列障碍、九列转移图、30 列例外和独立 SAT 检验各有独立程序与运行记录。英文首页的表格给出逐项命令和相应的预期输出。[复算索引](README.md#reproduce-a-result) · [全部程序与运行记录](verification/)

在 `manuscript/` 中，用 XeLaTeX 编译 `paper-zh.tex`，用 pdfLaTeX 编译 `paper-en.tex`。参考文献、数表和示意图均包含在源文件中。[LaTeX 源码](manuscript/) · [引用信息](CITATION.cff)
