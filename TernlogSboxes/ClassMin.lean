import TernlogSboxes.ClassMin.G00
import TernlogSboxes.ClassMin.G01
import TernlogSboxes.ClassMin.G02
import TernlogSboxes.ClassMin.G03
import TernlogSboxes.ClassMin.G04
import TernlogSboxes.ClassMin.G05
import TernlogSboxes.ClassMin.G06
import TernlogSboxes.ClassMin.G07
import TernlogSboxes.ClassMin.G08
import TernlogSboxes.ClassMin.G09
import TernlogSboxes.ClassMin.G10
import TernlogSboxes.ClassMin.G11
import TernlogSboxes.ClassMin.G12
import TernlogSboxes.ClassMin.G13
import TernlogSboxes.ClassMin.G14
import TernlogSboxes.ClassMin.H1_8_5
import TernlogSboxes.ClassMin.H1_8_6

/-!
# Every class minimum of appendix C

For each of the 302 rows, the listed program's gate count is the minimum over
all members of the class (affine equivalence as in `ClassReduce.lean`).
-/

namespace Ternlog.Classes
open Ternlog.Min

/-- `P` holds for every element, as nested pairs. -/
def AllP (P : Row → Prop) : List Row → Prop
  | [] => True
  | a :: l => P a ∧ AllP P l

theorem of_allP {P : Row → Prop} : ∀ l : List Row, AllP P l → ∀ r ∈ l, P r
  | [], _, _, h => by simp at h
  | a :: l, ⟨ha, hl⟩, r, hr => by
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ha
    · exact of_allP l hl r hr

set_option maxRecDepth 20000 in
theorem all_class_minimums : ∀ r ∈ rows, ClassMinimum r.member r.prog.gates.length :=
  of_allP rows ⟨c1_8_1_min, c1_8_2_min, c1_8_3_min, c1_8_4_min, c1_8_5_min, c1_8_6_min, c1_8_7_min, c1_8_8_min, c9_min, c10_min, c11_min, c12_min, c13_min, c14_min, c15_min, c16_min, c17_min, c18_min, c19_min, c20_min, c21_min, c22_min, c23_24_1_min, c23_24_2_min, c25_min, c26_min, c27_min, c28_min, c29_min, c30_min, c31_min, c32_min, c33_min, c34_36_1_min, c34_36_2_min, c34_36_3_min, c37_min, c38_min, c39_min, c40_min, c41_42_1_min, c41_42_2_min, c43_min, c44_min, c45_min, c46_min, c47_50_1_min, c47_50_2_min, c47_50_3_min, c47_50_4_min, c51_min, c52_min, c53_min, c54_min, c55_min, c56_min, c57_min, c58_min, c59_min, c60_min, c61_min, c62_min, c63_min, c64_min, c65_min, c66_min, c67_min, c68_min, c69_min, c70_min, c71_min, c72_min, c73_min, c74_76_1_min, c74_76_2_min, c74_76_3_min, c77_min, c78_min, c79_min, c80_min, c81_min, c82_min, c83_min, c84_min, c85_min, c86_min, c87_min, c88_min, c89_min, c90_min, c91_min, c92_min, c93_min, c94_min, c95_min, c96_min, c97_min, c98_min, c99_min, c100_min, c101_min, c102_min, c103_min, c104_min, c105_min, c106_min, c107_min, c108_min, c109_min, c110_min, c111_min, c112_min, c113_min, c114_min, c115_min, c116_min, c117_118_1_min, c117_118_2_min, c119_min, c120_min, c121_min, c122_min, c123_min, c124_min, c125_min, c126_min, c127_min, c128_min, c129_min, c130_min, c131_min, c132_min, c133_min, c134_min, c135_min, c136_min, c137_min, c138_min, c139_min, c140_min, c141_min, c142_min, c143_min, c144_min, c145_min, c146_min, c147_min, c148_min, c149_min, c150_min, c151_min, c152_min, c153_min, c154_min, c155_min, c156_min, c157_min, c158_min, c159_min, c160_min, c161_min, c162_min, c163_min, c164_min, c165_min, c166_min, c167_min, c168_min, c169_min, c170_min, c171_min, c172_min, c173_min, c174_min, c175_min, c176_min, c177_min, c178_min, c179_min, c180_min, c181_min, c182_min, c183_min, c184_min, c185_min, c186_min, c187_min, c188_min, c189_min, c190_min, c191_min, c192_min, c193_min, c194_min, c195_min, c196_min, c197_min, c198_min, c199_min, c200_min, c201_min, c202_min, c203_min, c204_min, c205_min, c206_min, c207_min, c208_min, c209_min, c210_min, c211_min, c212_min, c213_min, c214_min, c215_min, c216_min, c217_min, c218_min, c219_min, c220_min, c221_min, c222_min, c223_min, c224_min, c225_min, c226_min, c227_min, c228_min, c229_min, c230_min, c231_min, c232_min, c233_min, c234_min, c235_min, c236_min, c237_min, c238_min, c239_min, c240_min, c241_min, c242_min, c243_min, c244_min, c245_min, c246_min, c247_min, c248_min, c249_min, c250_min, c251_min, c252_min, c253_min, c254_min, c255_min, c256_min, c257_min, c258_min, c259_min, c260_min, c261_min, c262_min, c263_min, c264_min, c265_min, c266_min, c267_min, c268_min, c269_min, c270_min, c271_min, c272_min, c273_min, c274_min, c275_min, c276_min, c277_min, c278_min, c279_min, c280_min, c281_min, c282_min, c283_min, c284_min, c285_min, c286_min, c287_min, c288_min, c289_min, c290_min, c291_min, c292_min, c293_min, c294_min, c295_min, c296_min, c297_min, c298_min, c299_min, c300_min, c301_min, c302_min, trivial⟩

end Ternlog.Classes
