# 投稿材料 · Submission files

**Packing chromatic numbers of four-row toroidal grids**

王嘉昊（Wang Jia Hao） · 论文版本 v1.2.0 · 2026 年 11 月 30 日

[下载材料总包 / Download the complete package](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-submission-v1.2.0.zip)

## 文件用途 / Files

解压总包后，向 arXiv 上传下表第一行的源文件包。给读者审阅可直接使用英文或中文 PDF。

For arXiv, upload the LaTeX archive in the first row. The two PDFs are the reading copies.

| 用途 / Use | 文件 / File | 内容 |
|---|---|---|
| arXiv 上传 / LaTeX source | [four-row-tori-arxiv-v1.2.0.zip](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-arxiv-v1.2.0.zip) | 英文主文件 `paper.tex`、排版文件和 `anc/` 下的 Lean 证明、复算程序及记录 |
| arXiv 填表 / Metadata | [four-row-tori-arxiv-metadata-v1.2.0.txt](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-arxiv-metadata-v1.2.0.txt) | 可复制的英文标题、署名、摘要、分类、Comments 及许可 |
| 英文论文 / English preprint | [four-row-tori-v1.2.0.pdf](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-v1.2.0.pdf) | 17 页，与上传源包的排版结果逐页一致 |
| 中文论文 / Chinese edition | [four-row-tori-zh-v1.2.0.pdf](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-zh-v1.2.0.pdf) | 17 页，章节、定理和附录编号与英文版对应 |
| 单独复核 / Lean 4 supplement | [four-row-tori-lean-v1.2.0.zip](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-lean-v1.2.0.zip) | 与 `anc/lean/` 相同的证明，使用 Lean 4.19.0 |
| 下载校验 / SHA-256 | [four-row-tori-sha256-v1.2.0.txt](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-sha256-v1.2.0.txt) | 上述五个文件的 SHA-256 摘要 |

## arXiv 填报 / Submission details

使用 `pdfLaTeX` 编译 `paper.tex`。主分类为 **math.CO**（Combinatorics），MSC 2020 为 **05C15、05C12**。按 arXiv 的姓名索引顺序填写 **Jia Hao Wang**，姓 **Wang**，名 **Jia Hao**。作者选定的许可是 **arXiv.org perpetual, non-exclusive license to distribute**。生成预览后可与英文 PDF 对照。[TeX 上传说明](https://info.arxiv.org/help/submit_tex.html) · [作者元数据格式](https://info.arxiv.org/help/prep.html) · [arXiv 许可说明](https://info.arxiv.org/help/license/index.html)

## 论文导读 / Reading the proofs

- **所有列数的精确值。** 定理 1.1 给出每个 $q\ge3$ 的填充色数。第 3 节先独立确定 $3\le q\le19$ 的值，第 4.1 节末使用其中 $3\le q\le9$ 的七项，第 6 节汇合上下界完成分类。[第 3 节](https://github.com/Yanxxzz/four-row-torus-packing/blob/v1.2.0/manuscript/finite-zh.tex) · [第 6 节](https://github.com/Yanxxzz/four-row-torus-packing/blob/v1.2.0/manuscript/closing-zh.tex)
- **九色的闭合条件。** Jacobs、Jonck 与 Joubert 已证明 $16\mid q$ 时恰需九色。本文定理 4.2 给出逆向结论。二十列窗口迫使相邻两次出现的 9 相隔八列、位于相对的两行，因此在 $q\ge10$ 时，九色填法只能在 $16\mid q$ 时闭合。定理 4.3 进一步计数，保留行、列和颜色标号。[前人原文](https://doi.org/10.2478/s11533-013-0237-5) · [第 4.1 节](https://github.com/Yanxxzz/four-row-torus-packing/blob/v1.2.0/manuscript/local-zh.tex) · [Lean 定理索引](https://github.com/Yanxxzz/four-row-torus-packing/blob/v1.2.0/lean/README.md)

2026 年 11 月 30 日复查 GitHub 的公开仓库说明、代码和议题时，在所查材料中未见独立给出上述全列数分类的项目。相近的 AI 辅助研究处理的是圈的冠积 $C_n\odot K_2$。另一个名为 `torus.py` 的程序在环面上加入对角边，且使用不同的同色距离要求。[冠积预印本](https://github.com/PixieElysia/excess-coverage-arrays-and-corona-packing-colorings/blob/4d8a248f67545acc52bf196da3ef1d49f35cbb75/packing-corona/paper.md) · [环面程序的边定义](https://github.com/MathCompLab/Improved-bounds-on-Packing-Chromatic-Numbers-via-SAT-Solver/blob/2266b3ed163e009015b3a17bb21e7a7e264bde8a/torus.py#L239-L256) · [GitHub 索引范围](https://docs.github.com/en/search-github/github-code-search/about-github-code-search)
