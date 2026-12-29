# Upstream sources

These experiments use [constantterm/gln](https://github.com/constantterm/gln)
at commit `9924a353b78b2920c20fdf585ae0e302d6206451`. Clone it next to this
directory before reproducing the experiments.

```sh
git clone https://github.com/constantterm/gln.git data/gln
git -C data/gln switch --detach 9924a353b78b2920c20fdf585ae0e302d6206451
```

The original proof exports and the transformed and indexed material derived
from gln retain the upstream [Apache 2.0 license](LICENSE.gln). Ipse's
experiment scripts and explanatory text are covered by the Ipse repository
license. The reconstructed and factored proof exports are Ipse-generated
modifications to the upstream material.

The [index](index/INDEX.md) lists the comparator targets. The
[single-proof pilot](single-proof/README.md) describes the checked factoring
experiment and its metrics.
