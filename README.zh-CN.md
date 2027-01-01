# 三阶四元数 Hermitian 矩阵的非实隐藏左特征值

固定实部和正的虚部长度后，两个实线性方程组就能确定球面上所有非实隐藏左特征值。每个球面的解集只有三种可能，即空集、一对对径点或无穷多个点。这给出了 Shezifi 和 Vishkautsan [预印本问题 6.13(2)](https://arxiv.org/html/2612.13949v1#S6.SS4)要求的显式描述。

[英文研究说明与全部公式](NOTE.md) · [书面结论与 Lean 定理对照](CLAIMS.md) · [实际检查记录](verification/check.txt)

设 $M$ 是任意三阶四元数 Hermitian 矩阵。要找的是非实四元数 $\lambda$，使得 $Mv=\lambda v$ 在八元数向量中有非零解，在四元数向量中没有非零解。扩大的是向量的取值范围，$\lambda$ 始终属于四元数。Lean 的[定义](HiddenSpectrum/Octonions.lean)直接写出了这两个条件。

**2026 年 12 月 24 日文献补注**　同题工作包括 Kim 的开射线上界与 He 登记摘要中的固定方向多项式检验。He 的版本页此次无法取回，比较限于登记摘要。本项固定实部和半径，研究同一球面上全部可行方向。 [来源与原文](README.md)

## 候选值与球面方向的判定

**判断一个候选值**。令 $D_M(\lambda)$ 为 $(M-\lambda I)^*(M-\lambda I)$ 的 Moore 行列式，$\bar M$ 表示对每个元素分别取共轭。对任意非实 $\lambda$，[充要条件](HiddenSpectrum/Criterion.lean)为

$$
D_{\bar M}(\bar\lambda)=0,\qquad D_M(\lambda)\ne 0.
$$

**一次找出球面上的全部方向**。把候选值写成 $x+y$，其中 $x$ 为实数，$y$ 为纯虚四元数。固定 $x$ 和 $s=|y|^2>0$。按照[研究说明第 2 节](NOTE.md#2-explicit-directions-on-a-sphere)，为 $M$ 和 $\bar M$ 分别构造三个关于 $y$ 的实齐次线性方程，解空间记为 $K_M(x,s)$ 和 $K_{\bar M}(x,s)$。保留满足下式的方向，

$$
y\in K_{\bar M}(x,s)\setminus K_M(x,s),\qquad |y|^2=s.
$$

换句话说，先求共轭矩阵对应的解空间和球面的交，再去掉同时满足原矩阵三个方程的方向。[主定理](HiddenSpectrum/Geometry.lean)覆盖任意实部和任意正的虚部长度。每个这样的球面上，[答案只能是空集、一对对径点，或无穷多个点](HiddenSpectrum/SphereCases.lean)。

## 两个应用

对于实参数 $a,b,c,d$ 和矩阵

$$
M=\begin{pmatrix}d&-bk&aj\\bk&d&-ai\\-aj&ai&c\end{pmatrix},
$$

存在非实隐藏左特征值的充要条件是 $a\ne0$、$b\ne0$、$c=d-b$。满足条件时，全部非实隐藏左特征值为

$$
\{x+rk:(x-c)^2+r^2=2a^2,\quad r\ne0\}.
$$

[形式化证明](HiddenSpectrum/Examples.lean)还给出从自然数到这组值的单射，直接证明其无穷性。

另一个[具体矩阵](HiddenSpectrum/Planar.lean)满足原文命题 6.11 的标量三重积 $\tau=0$。它没有任何实隐藏左特征值，却有非实隐藏左特征值 $-i$。这说明仅依据该三重积无法把原文的实数排除结论延伸到非实情形。

## 复验和范围

安装 Git、Elan 和 Python 3.9 或更高版本，克隆仓库后在根目录运行

```sh
lake exe cache get
python verify.py
```

[英文首页](README.md#reproduce)列出了各条 Lean 命令。工具链固定为 Lean 4.19.0，Mathlib 和传递依赖的提交见 [lake-manifest.json](lake-manifest.json)。[公理审计](Audit.lean)覆盖项目全部声明，[内核重放](Replay.lean)在只导入外部依赖的新环境里重新检查项目证明。重放时，同名等式引理须逐项核对类型、参数和证明相同。

这是 AI 辅助完成的研究说明，给出集合的显式刻画，保留实部和虚部长度作为自由参数。本文不主张得到了任意矩阵全部根的根式公式，也不处理问题 6.13(1)。截至 2026 年 12 月 12 日，检索未发现相同方向分类的先行解答。原预印本发表不久，可能存在索引延迟。形式化验证不涉及首创权认定或同行评审。
