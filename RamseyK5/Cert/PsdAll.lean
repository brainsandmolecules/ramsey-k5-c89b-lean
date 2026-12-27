module

public import RamseyK5.Cert.Tables
public import RamseyK5.Cert.Aut6Disj0
public import RamseyK5.Cert.Aut6Disj1
public import RamseyK5.Cert.Aut6Disj2
public import RamseyK5.Cert.Aut6Disj3
public import RamseyK5.Cert.PsdT02
public import RamseyK5.Cert.PsdT4_0
public import RamseyK5.Cert.PsdT4_0_Chk
public import RamseyK5.Cert.PsdT4_1
public import RamseyK5.Cert.PsdT4_1_Chk
public import RamseyK5.Cert.PsdT4_2
public import RamseyK5.Cert.PsdT4_2_Chk
public import RamseyK5.Cert.PsdT4_3
public import RamseyK5.Cert.PsdT4_3_Chk
public import RamseyK5.Cert.PsdT4_4
public import RamseyK5.Cert.PsdT4_4_Chk
public import RamseyK5.Cert.PsdT4_5
public import RamseyK5.Cert.PsdT4_5_Chk
public import RamseyK5.Cert.PsdT4_6
public import RamseyK5.Cert.PsdT4_6_Chk
public import RamseyK5.Cert.PsdT6_0
public import RamseyK5.Cert.PsdT6_1
public import RamseyK5.Cert.PsdT6_2
public import RamseyK5.Cert.PsdT6_3
public import RamseyK5.Cert.PsdT6_4
public import RamseyK5.Cert.PsdT6_5
public import RamseyK5.Cert.PsdT6_6
public import RamseyK5.Cert.PsdT6_7
public import RamseyK5.Cert.PsdT6_8
public import RamseyK5.Cert.PsdT6_9
public import RamseyK5.Cert.PsdT6_10
public import RamseyK5.Cert.PsdT6_11
public import RamseyK5.Cert.PsdT6_12
public import RamseyK5.Cert.PsdT6_13
public import RamseyK5.Cert.PsdT6_14
public import RamseyK5.Cert.PsdT6_15

@[expose] public section

namespace C89bRamseyK5.Cert

def QBITS : Nat := 72
def QSHIFT : Nat := 1180591620717411303424
def SCALE : Nat := 1440000000000000000000
def TARGET : Nat := 122908415616000000000

theorem haut6_disj : ∀ τ, τ < rootMask6Arr.size → ∀ ρ ∈ allPerms6, ∀ τ', τ' < 78 →
    relabel6 (rootMask6Arr.getD τ 0) ρ = rootMask6Arr.getD τ' 0 → τ' = τ ∧ ρ ∈ aut6Arr.getD τ [] := by
  intro τ hτ ρ hρ τ' hτ' heq
  rw [hrm6_sz] at hτ
  rw [← hrm6_fn τ hτ, ← hrm6_fn τ' (by omega)] at heq
  rw [aut6Arr_getD τ hτ]
  by_cases h0 : τ < 39
  · exact haut6_disj_0 τ (by omega) h0 ρ hρ τ' hτ' heq
  · by_cases h1 : τ < 78
    · exact haut6_disj_1 τ (by omega) h1 ρ hρ τ' hτ' heq
    · by_cases h2 : τ < 117
      · exact haut6_disj_2 τ (by omega) h2 ρ hρ τ' hτ' heq
      · exact haut6_disj_3 τ (by omega) hτ ρ hρ τ' hτ' heq

def q4RowsArr : Array (List Nat) := #[b4_0_qRows, b4_1_qRows, b4_2_qRows, b4_3_qRows, b4_4_qRows, b4_5_qRows, b4_6_qRows]
def q4RowFn (τ i : Nat) : Nat :=
  match τ with
  | 0 => b4_0_qRow i
  | 1 => b4_1_qRow i
  | 2 => b4_2_qRow i
  | 3 => b4_3_qRow i
  | 4 => b4_4_qRow i
  | 5 => b4_5_qRow i
  | 6 => b4_6_qRow i
  | _ => 0
theorem hq4_len : ∀ τ, τ < 7 → (q4RowsArr.getD τ []).length = 272 := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact b4_0_qRows_len
  | 1, _ => exact b4_1_qRows_len
  | 2, _ => exact b4_2_qRows_len
  | 3, _ => exact b4_3_qRows_len
  | 4, _ => exact b4_4_qRows_len
  | 5, _ => exact b4_5_qRows_len
  | 6, _ => exact b4_6_qRows_len
  | _ + 7, hτ => omega
theorem hq4_fn : ∀ τ, τ < 7 → ∀ i, i < 272 → q4RowFn τ i = (q4RowsArr.getD τ []).getD i 0 := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact b4_0_qRow_eq
  | 1, _ => exact b4_1_qRow_eq
  | 2, _ => exact b4_2_qRow_eq
  | 3, _ => exact b4_3_qRow_eq
  | 4, _ => exact b4_4_qRow_eq
  | 5, _ => exact b4_5_qRow_eq
  | 6, _ => exact b4_6_qRow_eq
  | _ + 7, hτ => omega

def q6RowsArr : Array (List Nat) := #[b6_0_qRows, b6_1_qRows, b6_2_qRows, b6_3_qRows, b6_4_qRows, b6_5_qRows, b6_6_qRows, b6_7_qRows, b6_8_qRows, b6_9_qRows, b6_10_qRows, b6_11_qRows, b6_12_qRows, b6_13_qRows, b6_14_qRows, b6_15_qRows, b6_16_qRows, b6_17_qRows, b6_18_qRows, b6_19_qRows, b6_20_qRows, b6_21_qRows, b6_22_qRows, b6_23_qRows, b6_24_qRows, b6_25_qRows, b6_26_qRows, b6_27_qRows, b6_28_qRows, b6_29_qRows, b6_30_qRows, b6_31_qRows, b6_32_qRows, b6_33_qRows, b6_34_qRows, b6_35_qRows, b6_36_qRows, b6_37_qRows, b6_38_qRows, b6_39_qRows, b6_40_qRows, b6_41_qRows, b6_42_qRows, b6_43_qRows, b6_44_qRows, b6_45_qRows, b6_46_qRows, b6_47_qRows, b6_48_qRows, b6_49_qRows, b6_50_qRows, b6_51_qRows, b6_52_qRows, b6_53_qRows, b6_54_qRows, b6_55_qRows, b6_56_qRows, b6_57_qRows, b6_58_qRows, b6_59_qRows, b6_60_qRows, b6_61_qRows, b6_62_qRows, b6_63_qRows, b6_64_qRows, b6_65_qRows, b6_66_qRows, b6_67_qRows, b6_68_qRows, b6_69_qRows, b6_70_qRows, b6_71_qRows, b6_72_qRows, b6_73_qRows, b6_74_qRows, b6_75_qRows, b6_76_qRows, b6_77_qRows]
def q6RowFn (τ i : Nat) : Nat :=
  if τ < 78 then (if τ < 39 then (if τ < 19 then (if τ < 9 then (if τ < 4 then (if τ < 2 then (if τ < 1 then b6_0_qRow i else b6_1_qRow i) else (if τ < 3 then b6_2_qRow i else b6_3_qRow i)) else (if τ < 6 then (if τ < 5 then b6_4_qRow i else b6_5_qRow i) else (if τ < 7 then b6_6_qRow i else (if τ < 8 then b6_7_qRow i else b6_8_qRow i)))) else (if τ < 14 then (if τ < 11 then (if τ < 10 then b6_9_qRow i else b6_10_qRow i) else (if τ < 12 then b6_11_qRow i else (if τ < 13 then b6_12_qRow i else b6_13_qRow i))) else (if τ < 16 then (if τ < 15 then b6_14_qRow i else b6_15_qRow i) else (if τ < 17 then b6_16_qRow i else (if τ < 18 then b6_17_qRow i else b6_18_qRow i))))) else (if τ < 29 then (if τ < 24 then (if τ < 21 then (if τ < 20 then b6_19_qRow i else b6_20_qRow i) else (if τ < 22 then b6_21_qRow i else (if τ < 23 then b6_22_qRow i else b6_23_qRow i))) else (if τ < 26 then (if τ < 25 then b6_24_qRow i else b6_25_qRow i) else (if τ < 27 then b6_26_qRow i else (if τ < 28 then b6_27_qRow i else b6_28_qRow i)))) else (if τ < 34 then (if τ < 31 then (if τ < 30 then b6_29_qRow i else b6_30_qRow i) else (if τ < 32 then b6_31_qRow i else (if τ < 33 then b6_32_qRow i else b6_33_qRow i))) else (if τ < 36 then (if τ < 35 then b6_34_qRow i else b6_35_qRow i) else (if τ < 37 then b6_36_qRow i else (if τ < 38 then b6_37_qRow i else b6_38_qRow i)))))) else (if τ < 58 then (if τ < 48 then (if τ < 43 then (if τ < 41 then (if τ < 40 then b6_39_qRow i else b6_40_qRow i) else (if τ < 42 then b6_41_qRow i else b6_42_qRow i)) else (if τ < 45 then (if τ < 44 then b6_43_qRow i else b6_44_qRow i) else (if τ < 46 then b6_45_qRow i else (if τ < 47 then b6_46_qRow i else b6_47_qRow i)))) else (if τ < 53 then (if τ < 50 then (if τ < 49 then b6_48_qRow i else b6_49_qRow i) else (if τ < 51 then b6_50_qRow i else (if τ < 52 then b6_51_qRow i else b6_52_qRow i))) else (if τ < 55 then (if τ < 54 then b6_53_qRow i else b6_54_qRow i) else (if τ < 56 then b6_55_qRow i else (if τ < 57 then b6_56_qRow i else b6_57_qRow i))))) else (if τ < 68 then (if τ < 63 then (if τ < 60 then (if τ < 59 then b6_58_qRow i else b6_59_qRow i) else (if τ < 61 then b6_60_qRow i else (if τ < 62 then b6_61_qRow i else b6_62_qRow i))) else (if τ < 65 then (if τ < 64 then b6_63_qRow i else b6_64_qRow i) else (if τ < 66 then b6_65_qRow i else (if τ < 67 then b6_66_qRow i else b6_67_qRow i)))) else (if τ < 73 then (if τ < 70 then (if τ < 69 then b6_68_qRow i else b6_69_qRow i) else (if τ < 71 then b6_70_qRow i else (if τ < 72 then b6_71_qRow i else b6_72_qRow i))) else (if τ < 75 then (if τ < 74 then b6_73_qRow i else b6_74_qRow i) else (if τ < 76 then b6_75_qRow i else (if τ < 77 then b6_76_qRow i else b6_77_qRow i))))))) else 0
theorem hq6_len : ∀ τ, τ < 78 → (q6RowsArr.getD τ []).length = 64 := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact b6_0_qRows_len
  | 1, _ => exact b6_1_qRows_len
  | 2, _ => exact b6_2_qRows_len
  | 3, _ => exact b6_3_qRows_len
  | 4, _ => exact b6_4_qRows_len
  | 5, _ => exact b6_5_qRows_len
  | 6, _ => exact b6_6_qRows_len
  | 7, _ => exact b6_7_qRows_len
  | 8, _ => exact b6_8_qRows_len
  | 9, _ => exact b6_9_qRows_len
  | 10, _ => exact b6_10_qRows_len
  | 11, _ => exact b6_11_qRows_len
  | 12, _ => exact b6_12_qRows_len
  | 13, _ => exact b6_13_qRows_len
  | 14, _ => exact b6_14_qRows_len
  | 15, _ => exact b6_15_qRows_len
  | 16, _ => exact b6_16_qRows_len
  | 17, _ => exact b6_17_qRows_len
  | 18, _ => exact b6_18_qRows_len
  | 19, _ => exact b6_19_qRows_len
  | 20, _ => exact b6_20_qRows_len
  | 21, _ => exact b6_21_qRows_len
  | 22, _ => exact b6_22_qRows_len
  | 23, _ => exact b6_23_qRows_len
  | 24, _ => exact b6_24_qRows_len
  | 25, _ => exact b6_25_qRows_len
  | 26, _ => exact b6_26_qRows_len
  | 27, _ => exact b6_27_qRows_len
  | 28, _ => exact b6_28_qRows_len
  | 29, _ => exact b6_29_qRows_len
  | 30, _ => exact b6_30_qRows_len
  | 31, _ => exact b6_31_qRows_len
  | 32, _ => exact b6_32_qRows_len
  | 33, _ => exact b6_33_qRows_len
  | 34, _ => exact b6_34_qRows_len
  | 35, _ => exact b6_35_qRows_len
  | 36, _ => exact b6_36_qRows_len
  | 37, _ => exact b6_37_qRows_len
  | 38, _ => exact b6_38_qRows_len
  | 39, _ => exact b6_39_qRows_len
  | 40, _ => exact b6_40_qRows_len
  | 41, _ => exact b6_41_qRows_len
  | 42, _ => exact b6_42_qRows_len
  | 43, _ => exact b6_43_qRows_len
  | 44, _ => exact b6_44_qRows_len
  | 45, _ => exact b6_45_qRows_len
  | 46, _ => exact b6_46_qRows_len
  | 47, _ => exact b6_47_qRows_len
  | 48, _ => exact b6_48_qRows_len
  | 49, _ => exact b6_49_qRows_len
  | 50, _ => exact b6_50_qRows_len
  | 51, _ => exact b6_51_qRows_len
  | 52, _ => exact b6_52_qRows_len
  | 53, _ => exact b6_53_qRows_len
  | 54, _ => exact b6_54_qRows_len
  | 55, _ => exact b6_55_qRows_len
  | 56, _ => exact b6_56_qRows_len
  | 57, _ => exact b6_57_qRows_len
  | 58, _ => exact b6_58_qRows_len
  | 59, _ => exact b6_59_qRows_len
  | 60, _ => exact b6_60_qRows_len
  | 61, _ => exact b6_61_qRows_len
  | 62, _ => exact b6_62_qRows_len
  | 63, _ => exact b6_63_qRows_len
  | 64, _ => exact b6_64_qRows_len
  | 65, _ => exact b6_65_qRows_len
  | 66, _ => exact b6_66_qRows_len
  | 67, _ => exact b6_67_qRows_len
  | 68, _ => exact b6_68_qRows_len
  | 69, _ => exact b6_69_qRows_len
  | 70, _ => exact b6_70_qRows_len
  | 71, _ => exact b6_71_qRows_len
  | 72, _ => exact b6_72_qRows_len
  | 73, _ => exact b6_73_qRows_len
  | 74, _ => exact b6_74_qRows_len
  | 75, _ => exact b6_75_qRows_len
  | 76, _ => exact b6_76_qRows_len
  | 77, _ => exact b6_77_qRows_len
  | _ + 78, hτ => omega
theorem hq6_fn : ∀ τ, τ < 78 → ∀ i, i < 64 → q6RowFn τ i = (q6RowsArr.getD τ []).getD i 0 := by
  intro τ hτ
  match τ, hτ with
  | 0, _ => exact b6_0_qRow_eq
  | 1, _ => exact b6_1_qRow_eq
  | 2, _ => exact b6_2_qRow_eq
  | 3, _ => exact b6_3_qRow_eq
  | 4, _ => exact b6_4_qRow_eq
  | 5, _ => exact b6_5_qRow_eq
  | 6, _ => exact b6_6_qRow_eq
  | 7, _ => exact b6_7_qRow_eq
  | 8, _ => exact b6_8_qRow_eq
  | 9, _ => exact b6_9_qRow_eq
  | 10, _ => exact b6_10_qRow_eq
  | 11, _ => exact b6_11_qRow_eq
  | 12, _ => exact b6_12_qRow_eq
  | 13, _ => exact b6_13_qRow_eq
  | 14, _ => exact b6_14_qRow_eq
  | 15, _ => exact b6_15_qRow_eq
  | 16, _ => exact b6_16_qRow_eq
  | 17, _ => exact b6_17_qRow_eq
  | 18, _ => exact b6_18_qRow_eq
  | 19, _ => exact b6_19_qRow_eq
  | 20, _ => exact b6_20_qRow_eq
  | 21, _ => exact b6_21_qRow_eq
  | 22, _ => exact b6_22_qRow_eq
  | 23, _ => exact b6_23_qRow_eq
  | 24, _ => exact b6_24_qRow_eq
  | 25, _ => exact b6_25_qRow_eq
  | 26, _ => exact b6_26_qRow_eq
  | 27, _ => exact b6_27_qRow_eq
  | 28, _ => exact b6_28_qRow_eq
  | 29, _ => exact b6_29_qRow_eq
  | 30, _ => exact b6_30_qRow_eq
  | 31, _ => exact b6_31_qRow_eq
  | 32, _ => exact b6_32_qRow_eq
  | 33, _ => exact b6_33_qRow_eq
  | 34, _ => exact b6_34_qRow_eq
  | 35, _ => exact b6_35_qRow_eq
  | 36, _ => exact b6_36_qRow_eq
  | 37, _ => exact b6_37_qRow_eq
  | 38, _ => exact b6_38_qRow_eq
  | 39, _ => exact b6_39_qRow_eq
  | 40, _ => exact b6_40_qRow_eq
  | 41, _ => exact b6_41_qRow_eq
  | 42, _ => exact b6_42_qRow_eq
  | 43, _ => exact b6_43_qRow_eq
  | 44, _ => exact b6_44_qRow_eq
  | 45, _ => exact b6_45_qRow_eq
  | 46, _ => exact b6_46_qRow_eq
  | 47, _ => exact b6_47_qRow_eq
  | 48, _ => exact b6_48_qRow_eq
  | 49, _ => exact b6_49_qRow_eq
  | 50, _ => exact b6_50_qRow_eq
  | 51, _ => exact b6_51_qRow_eq
  | 52, _ => exact b6_52_qRow_eq
  | 53, _ => exact b6_53_qRow_eq
  | 54, _ => exact b6_54_qRow_eq
  | 55, _ => exact b6_55_qRow_eq
  | 56, _ => exact b6_56_qRow_eq
  | 57, _ => exact b6_57_qRow_eq
  | 58, _ => exact b6_58_qRow_eq
  | 59, _ => exact b6_59_qRow_eq
  | 60, _ => exact b6_60_qRow_eq
  | 61, _ => exact b6_61_qRow_eq
  | 62, _ => exact b6_62_qRow_eq
  | 63, _ => exact b6_63_qRow_eq
  | 64, _ => exact b6_64_qRow_eq
  | 65, _ => exact b6_65_qRow_eq
  | 66, _ => exact b6_66_qRow_eq
  | 67, _ => exact b6_67_qRow_eq
  | 68, _ => exact b6_68_qRow_eq
  | 69, _ => exact b6_69_qRow_eq
  | 70, _ => exact b6_70_qRow_eq
  | 71, _ => exact b6_71_qRow_eq
  | 72, _ => exact b6_72_qRow_eq
  | 73, _ => exact b6_73_qRow_eq
  | 74, _ => exact b6_74_qRow_eq
  | 75, _ => exact b6_75_qRow_eq
  | 76, _ => exact b6_76_qRow_eq
  | 77, _ => exact b6_77_qRow_eq
  | _ + 78, hτ => omega

def block0 : FlagBlock := ⟨0, 11, lut4Fn, packedMatToArray QBITS QSHIFT 11 b0_qRows⟩
def block2 : FlagBlock := ⟨2, 120, lut23Fn, packedMatToArray QBITS QSHIFT 120 b2_qRows⟩
def blocks4 : List FlagBlock := (List.range 7).map fun τ => mkBlock4 (rootMask4Arr.getD τ 0) lut42Fn (packedMatToArray QBITS QSHIFT 272 (q4RowsArr.getD τ []))
def blocks6 : List FlagBlock := (List.range 78).map fun τ => mkBlock6 (rootMask6Arr.getD τ 0) (packedMatToArray QBITS QSHIFT 64 (q6RowsArr.getD τ []))
def certF (g : Nat) : Int := evalBlock block0 g + evalBlock block2 g + evalBlockList blocks4 g + evalBlockList blocks6 g

def err0 : Nat := 11 * (famOverlapConst 0 * 9939 * 9939)
def err2 : Nat := 18 * (famOverlapConst 2 * 833797273 * 833797273)
def err4Fn (k : Nat) : Nat :=
  match k with
  | 0 => 38 * (famOverlapConst 4 * 2131141577 * 2131141577)
  | 1 => 45 * (famOverlapConst 4 * 2528736594 * 2528736594)
  | 2 => 54 * (famOverlapConst 4 * 6352695505 * 6352695505)
  | 3 => 53 * (famOverlapConst 4 * 4766042214 * 4766042214)
  | 4 => 51 * (famOverlapConst 4 * 6884183792 * 6884183792)
  | 5 => 34 * (famOverlapConst 4 * 4638318042 * 4638318042)
  | 6 => 1 * (famOverlapConst 4 * 1 * 1)
  | _ => 0
def errs4 : List Nat := (List.range 7).map err4Fn
def err6Fn (k : Nat) : Nat :=
  match k with
  | 0 => 34 * (famOverlapConst 6 * 472856 * 472856)
  | 1 => 34 * (famOverlapConst 6 * 1058149 * 1058149)
  | 2 => 34 * (famOverlapConst 6 * 485705486 * 485705486)
  | 3 => 34 * (famOverlapConst 6 * 2885216171 * 2885216171)
  | 4 => 34 * (famOverlapConst 6 * 1400083 * 1400083)
  | 5 => 22 * (famOverlapConst 6 * 1950532 * 1950532)
  | 6 => 24 * (famOverlapConst 6 * 760685212 * 760685212)
  | 7 => 22 * (famOverlapConst 6 * 2997770042 * 2997770042)
  | 8 => 22 * (famOverlapConst 6 * 1548149 * 1548149)
  | 9 => 13 * (famOverlapConst 6 * 10384318400 * 10384318400)
  | 10 => 34 * (famOverlapConst 6 * 1120966 * 1120966)
  | 11 => 13 * (famOverlapConst 6 * 6656945528 * 6656945528)
  | 12 => 13 * (famOverlapConst 6 * 5776286538 * 5776286538)
  | 13 => 22 * (famOverlapConst 6 * 19071570772 * 19071570772)
  | 14 => 12 * (famOverlapConst 6 * 1581080 * 1581080)
  | 15 => 24 * (famOverlapConst 6 * 5644214946 * 5644214946)
  | 16 => 22 * (famOverlapConst 6 * 1441781 * 1441781)
  | 17 => 12 * (famOverlapConst 6 * 1432615 * 1432615)
  | 18 => 24 * (famOverlapConst 6 * 1734516 * 1734516)
  | 19 => 14 * (famOverlapConst 6 * 16556795119 * 16556795119)
  | 20 => 16 * (famOverlapConst 6 * 11121691212 * 11121691212)
  | 21 => 11 * (famOverlapConst 6 * 12905792349 * 12905792349)
  | 22 => 34 * (famOverlapConst 6 * 2851779692 * 2851779692)
  | 23 => 22 * (famOverlapConst 6 * 1106028628 * 1106028628)
  | 24 => 11 * (famOverlapConst 6 * 21091497385 * 21091497385)
  | 25 => 25 * (famOverlapConst 6 * 12541602541 * 12541602541)
  | 26 => 24 * (famOverlapConst 6 * 3369249216 * 3369249216)
  | 27 => 17 * (famOverlapConst 6 * 21303861892 * 21303861892)
  | 28 => 22 * (famOverlapConst 6 * 3431776510 * 3431776510)
  | 29 => 23 * (famOverlapConst 6 * 13225616314 * 13225616314)
  | 30 => 22 * (famOverlapConst 6 * 1911042038 * 1911042038)
  | 31 => 21 * (famOverlapConst 6 * 6549319410 * 6549319410)
  | 32 => 13 * (famOverlapConst 6 * 4042514093 * 4042514093)
  | 33 => 34 * (famOverlapConst 6 * 3970502777 * 3970502777)
  | 34 => 22 * (famOverlapConst 6 * 1463863 * 1463863)
  | 35 => 23 * (famOverlapConst 6 * 2842092934 * 2842092934)
  | 36 => 14 * (famOverlapConst 6 * 8134770484 * 8134770484)
  | 37 => 13 * (famOverlapConst 6 * 6193104310 * 6193104310)
  | 38 => 12 * (famOverlapConst 6 * 14915216036 * 14915216036)
  | 39 => 12 * (famOverlapConst 6 * 8137166422 * 8137166422)
  | 40 => 22 * (famOverlapConst 6 * 1527901 * 1527901)
  | 41 => 22 * (famOverlapConst 6 * 186105523 * 186105523)
  | 42 => 17 * (famOverlapConst 6 * 12371649283 * 12371649283)
  | 43 => 24 * (famOverlapConst 6 * 21463403716 * 21463403716)
  | 44 => 20 * (famOverlapConst 6 * 11808151945 * 11808151945)
  | 45 => 12 * (famOverlapConst 6 * 3601298155 * 3601298155)
  | 46 => 14 * (famOverlapConst 6 * 28637382577 * 28637382577)
  | 47 => 17 * (famOverlapConst 6 * 19307117155 * 19307117155)
  | 48 => 12 * (famOverlapConst 6 * 1655497 * 1655497)
  | 49 => 11 * (famOverlapConst 6 * 18211563848 * 18211563848)
  | 50 => 22 * (famOverlapConst 6 * 7379134361 * 7379134361)
  | 51 => 22 * (famOverlapConst 6 * 1104142 * 1104142)
  | 52 => 22 * (famOverlapConst 6 * 1280193267 * 1280193267)
  | 53 => 12 * (famOverlapConst 6 * 1019883127 * 1019883127)
  | 54 => 22 * (famOverlapConst 6 * 2465897684 * 2465897684)
  | 55 => 12 * (famOverlapConst 6 * 8347928609 * 8347928609)
  | 56 => 21 * (famOverlapConst 6 * 25761335345 * 25761335345)
  | 57 => 12 * (famOverlapConst 6 * 11076039982 * 11076039982)
  | 58 => 18 * (famOverlapConst 6 * 16751298145 * 16751298145)
  | 59 => 22 * (famOverlapConst 6 * 2257832 * 2257832)
  | 60 => 23 * (famOverlapConst 6 * 15057724477 * 15057724477)
  | 61 => 22 * (famOverlapConst 6 * 15973980796 * 15973980796)
  | 62 => 33 * (famOverlapConst 6 * 3434659911 * 3434659911)
  | 63 => 34 * (famOverlapConst 6 * 918612 * 918612)
  | 64 => 12 * (famOverlapConst 6 * 5157089253 * 5157089253)
  | 65 => 11 * (famOverlapConst 6 * 21658399763 * 21658399763)
  | 66 => 27 * (famOverlapConst 6 * 13104432594 * 13104432594)
  | 67 => 22 * (famOverlapConst 6 * 5063295602 * 5063295602)
  | 68 => 22 * (famOverlapConst 6 * 3415815542 * 3415815542)
  | 69 => 23 * (famOverlapConst 6 * 17796851437 * 17796851437)
  | 70 => 17 * (famOverlapConst 6 * 18849218977 * 18849218977)
  | 71 => 22 * (famOverlapConst 6 * 23389562300 * 23389562300)
  | 72 => 13 * (famOverlapConst 6 * 10010570330 * 10010570330)
  | 73 => 22 * (famOverlapConst 6 * 1708166 * 1708166)
  | 74 => 22 * (famOverlapConst 6 * 863465 * 863465)
  | 75 => 22 * (famOverlapConst 6 * 5872176574 * 5872176574)
  | 76 => 22 * (famOverlapConst 6 * 1649233 * 1649233)
  | 77 => 23 * (famOverlapConst 6 * 12326842755 * 12326842755)
  | _ => 0
def errs6 : List Nat := (List.range 78).map err6Fn
def errTotal : Nat := err0 + err2 + sumListNat errs4 id + sumListNat errs6 id

theorem hpsd_cert : ∀ (n : Nat) (hn : 8 ≤ n) (c : Fin n → Fin n → Bool), IsSymmetric c →
    -(errTotal : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => certF (inducedMask8 (by omega) c φ)) := by
  intro n hn c hsym
  have h0 : -(err0 : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => evalBlock block0 (inducedMask8 (by omega) c φ)) :=
    evalBlock_lower_bound_of_packedKronecker hn c hsym 0 11 lut4Fn (Or.inl rfl) 40 11 9939 QBITS QSHIFT 11 b0_fwd b0_qRows b0_psd_chk
  have h2 : -(err2 : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => evalBlock block2 (inducedMask8 (by omega) c φ)) :=
    evalBlock_lower_bound_of_packedKronecker hn c hsym 2 120 lut23Fn (Or.inr (Or.inl rfl)) 72 18 833797273 QBITS QSHIFT 8 b2_fwd b2_qRows b2_psd_chk
  have h4 : -((sumListNat errs4 id : Nat) : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => evalBlockList blocks4 (inducedMask8 (by omega) c φ)) := by
    apply evalBlockList_lower_bound hn c blocks4 errs4 (by simp [blocks4, errs4])
    intro k hk
    simp only [blocks4, errs4, List.getElem_map, List.getElem_range, mkBlock4]
    match k, hk with
    | 0, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 0 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 72 38 2131141577 QBITS QSHIFT 8 b4_0_fwd b4_0_qRows b4_0_psd_chk
    | 1, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 1 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 72 45 2528736594 QBITS QSHIFT 8 b4_1_fwd b4_1_qRows b4_1_psd_chk
    | 2, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 2 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 80 54 6352695505 QBITS QSHIFT 8 b4_2_fwd b4_2_qRows b4_2_psd_chk
    | 3, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 3 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 80 53 4766042214 QBITS QSHIFT 8 b4_3_fwd b4_3_qRows b4_3_psd_chk
    | 4, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 4 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 80 51 6884183792 QBITS QSHIFT 8 b4_4_fwd b4_4_qRows b4_4_psd_chk
    | 5, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 5 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 72 34 4638318042 QBITS QSHIFT 8 b4_5_fwd b4_5_qRows b4_5_psd_chk
    | 6, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 4 272 (fun m => if m % 64 == rootMask4Arr.getD 6 0 then lut42Fn (m / 64) else 272) (Or.inr (Or.inr (Or.inl rfl))) 8 1 1 QBITS QSHIFT 8 b4_6_fwd b4_6_qRows b4_6_psd_chk
    | _ + 7, hk => simp [blocks4] at hk; omega
  have h6 : -((sumListNat errs6 id : Nat) : Int) * (falling n 7 : Int) ≤ sumListInt (injTuples n 8) (fun φ => evalBlockList blocks6 (inducedMask8 (by omega) c φ)) := by
    apply evalBlockList_lower_bound hn c blocks6 errs6 (by simp [blocks6, errs6])
    intro k hk
    simp only [blocks6, errs6, List.getElem_map, List.getElem_range, mkBlock6]
    match k, hk with
    | 0, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 0 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 34 472856 QBITS QSHIFT 8 b6_0_fwd b6_0_qRows b6_0_psd_chk
    | 1, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 1 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 34 1058149 QBITS QSHIFT 8 b6_1_fwd b6_1_qRows b6_1_psd_chk
    | 2, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 2 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 34 485705486 QBITS QSHIFT 8 b6_2_fwd b6_2_qRows b6_2_psd_chk
    | 3, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 3 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 34 2885216171 QBITS QSHIFT 8 b6_3_fwd b6_3_qRows b6_3_psd_chk
    | 4, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 4 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 34 1400083 QBITS QSHIFT 8 b6_4_fwd b6_4_qRows b6_4_psd_chk
    | 5, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 5 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 56 22 1950532 QBITS QSHIFT 8 b6_5_fwd b6_5_qRows b6_5_psd_chk
    | 6, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 6 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 24 760685212 QBITS QSHIFT 8 b6_6_fwd b6_6_qRows b6_6_psd_chk
    | 7, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 7 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 2997770042 QBITS QSHIFT 8 b6_7_fwd b6_7_qRows b6_7_psd_chk
    | 8, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 8 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 22 1548149 QBITS QSHIFT 8 b6_8_fwd b6_8_qRows b6_8_psd_chk
    | 9, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 9 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 13 10384318400 QBITS QSHIFT 8 b6_9_fwd b6_9_qRows b6_9_psd_chk
    | 10, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 10 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 34 1120966 QBITS QSHIFT 8 b6_10_fwd b6_10_qRows b6_10_psd_chk
    | 11, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 11 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 13 6656945528 QBITS QSHIFT 8 b6_11_fwd b6_11_qRows b6_11_psd_chk
    | 12, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 12 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 13 5776286538 QBITS QSHIFT 8 b6_12_fwd b6_12_qRows b6_12_psd_chk
    | 13, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 13 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 22 19071570772 QBITS QSHIFT 8 b6_13_fwd b6_13_qRows b6_13_psd_chk
    | 14, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 14 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 12 1581080 QBITS QSHIFT 8 b6_14_fwd b6_14_qRows b6_14_psd_chk
    | 15, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 15 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 24 5644214946 QBITS QSHIFT 8 b6_15_fwd b6_15_qRows b6_15_psd_chk
    | 16, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 16 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 22 1441781 QBITS QSHIFT 8 b6_16_fwd b6_16_qRows b6_16_psd_chk
    | 17, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 17 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 12 1432615 QBITS QSHIFT 8 b6_17_fwd b6_17_qRows b6_17_psd_chk
    | 18, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 18 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 56 24 1734516 QBITS QSHIFT 8 b6_18_fwd b6_18_qRows b6_18_psd_chk
    | 19, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 19 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 14 16556795119 QBITS QSHIFT 8 b6_19_fwd b6_19_qRows b6_19_psd_chk
    | 20, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 20 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 16 11121691212 QBITS QSHIFT 8 b6_20_fwd b6_20_qRows b6_20_psd_chk
    | 21, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 21 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 11 12905792349 QBITS QSHIFT 8 b6_21_fwd b6_21_qRows b6_21_psd_chk
    | 22, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 22 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 34 2851779692 QBITS QSHIFT 8 b6_22_fwd b6_22_qRows b6_22_psd_chk
    | 23, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 23 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 1106028628 QBITS QSHIFT 8 b6_23_fwd b6_23_qRows b6_23_psd_chk
    | 24, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 24 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 11 21091497385 QBITS QSHIFT 8 b6_24_fwd b6_24_qRows b6_24_psd_chk
    | 25, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 25 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 25 12541602541 QBITS QSHIFT 8 b6_25_fwd b6_25_qRows b6_25_psd_chk
    | 26, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 26 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 24 3369249216 QBITS QSHIFT 8 b6_26_fwd b6_26_qRows b6_26_psd_chk
    | 27, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 27 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 17 21303861892 QBITS QSHIFT 8 b6_27_fwd b6_27_qRows b6_27_psd_chk
    | 28, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 28 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 3431776510 QBITS QSHIFT 8 b6_28_fwd b6_28_qRows b6_28_psd_chk
    | 29, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 29 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 23 13225616314 QBITS QSHIFT 8 b6_29_fwd b6_29_qRows b6_29_psd_chk
    | 30, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 30 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 1911042038 QBITS QSHIFT 8 b6_30_fwd b6_30_qRows b6_30_psd_chk
    | 31, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 31 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 21 6549319410 QBITS QSHIFT 8 b6_31_fwd b6_31_qRows b6_31_psd_chk
    | 32, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 32 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 13 4042514093 QBITS QSHIFT 8 b6_32_fwd b6_32_qRows b6_32_psd_chk
    | 33, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 33 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 34 3970502777 QBITS QSHIFT 8 b6_33_fwd b6_33_qRows b6_33_psd_chk
    | 34, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 34 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 22 1463863 QBITS QSHIFT 8 b6_34_fwd b6_34_qRows b6_34_psd_chk
    | 35, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 35 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 23 2842092934 QBITS QSHIFT 8 b6_35_fwd b6_35_qRows b6_35_psd_chk
    | 36, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 36 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 14 8134770484 QBITS QSHIFT 8 b6_36_fwd b6_36_qRows b6_36_psd_chk
    | 37, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 37 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 13 6193104310 QBITS QSHIFT 8 b6_37_fwd b6_37_qRows b6_37_psd_chk
    | 38, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 38 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 12 14915216036 QBITS QSHIFT 8 b6_38_fwd b6_38_qRows b6_38_psd_chk
    | 39, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 39 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 12 8137166422 QBITS QSHIFT 8 b6_39_fwd b6_39_qRows b6_39_psd_chk
    | 40, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 40 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 22 1527901 QBITS QSHIFT 8 b6_40_fwd b6_40_qRows b6_40_psd_chk
    | 41, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 41 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 64 22 186105523 QBITS QSHIFT 8 b6_41_fwd b6_41_qRows b6_41_psd_chk
    | 42, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 42 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 17 12371649283 QBITS QSHIFT 8 b6_42_fwd b6_42_qRows b6_42_psd_chk
    | 43, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 43 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 24 21463403716 QBITS QSHIFT 8 b6_43_fwd b6_43_qRows b6_43_psd_chk
    | 44, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 44 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 20 11808151945 QBITS QSHIFT 8 b6_44_fwd b6_44_qRows b6_44_psd_chk
    | 45, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 45 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 12 3601298155 QBITS QSHIFT 8 b6_45_fwd b6_45_qRows b6_45_psd_chk
    | 46, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 46 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 14 28637382577 QBITS QSHIFT 8 b6_46_fwd b6_46_qRows b6_46_psd_chk
    | 47, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 47 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 17 19307117155 QBITS QSHIFT 8 b6_47_fwd b6_47_qRows b6_47_psd_chk
    | 48, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 48 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 12 1655497 QBITS QSHIFT 8 b6_48_fwd b6_48_qRows b6_48_psd_chk
    | 49, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 49 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 11 18211563848 QBITS QSHIFT 8 b6_49_fwd b6_49_qRows b6_49_psd_chk
    | 50, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 50 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 22 7379134361 QBITS QSHIFT 8 b6_50_fwd b6_50_qRows b6_50_psd_chk
    | 51, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 51 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 22 1104142 QBITS QSHIFT 8 b6_51_fwd b6_51_qRows b6_51_psd_chk
    | 52, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 52 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 1280193267 QBITS QSHIFT 8 b6_52_fwd b6_52_qRows b6_52_psd_chk
    | 53, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 53 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 12 1019883127 QBITS QSHIFT 8 b6_53_fwd b6_53_qRows b6_53_psd_chk
    | 54, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 54 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 2465897684 QBITS QSHIFT 8 b6_54_fwd b6_54_qRows b6_54_psd_chk
    | 55, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 55 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 12 8347928609 QBITS QSHIFT 8 b6_55_fwd b6_55_qRows b6_55_psd_chk
    | 56, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 56 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 21 25761335345 QBITS QSHIFT 8 b6_56_fwd b6_56_qRows b6_56_psd_chk
    | 57, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 57 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 12 11076039982 QBITS QSHIFT 8 b6_57_fwd b6_57_qRows b6_57_psd_chk
    | 58, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 58 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 18 16751298145 QBITS QSHIFT 8 b6_58_fwd b6_58_qRows b6_58_psd_chk
    | 59, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 59 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 56 22 2257832 QBITS QSHIFT 8 b6_59_fwd b6_59_qRows b6_59_psd_chk
    | 60, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 60 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 23 15057724477 QBITS QSHIFT 8 b6_60_fwd b6_60_qRows b6_60_psd_chk
    | 61, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 61 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 22 15973980796 QBITS QSHIFT 8 b6_61_fwd b6_61_qRows b6_61_psd_chk
    | 62, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 62 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 33 3434659911 QBITS QSHIFT 8 b6_62_fwd b6_62_qRows b6_62_psd_chk
    | 63, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 63 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 34 918612 QBITS QSHIFT 8 b6_63_fwd b6_63_qRows b6_63_psd_chk
    | 64, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 64 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 12 5157089253 QBITS QSHIFT 8 b6_64_fwd b6_64_qRows b6_64_psd_chk
    | 65, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 65 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 11 21658399763 QBITS QSHIFT 8 b6_65_fwd b6_65_qRows b6_65_psd_chk
    | 66, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 66 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 27 13104432594 QBITS QSHIFT 8 b6_66_fwd b6_66_qRows b6_66_psd_chk
    | 67, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 67 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 5063295602 QBITS QSHIFT 8 b6_67_fwd b6_67_qRows b6_67_psd_chk
    | 68, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 68 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 3415815542 QBITS QSHIFT 8 b6_68_fwd b6_68_qRows b6_68_psd_chk
    | 69, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 69 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 23 17796851437 QBITS QSHIFT 8 b6_69_fwd b6_69_qRows b6_69_psd_chk
    | 70, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 70 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 17 18849218977 QBITS QSHIFT 8 b6_70_fwd b6_70_qRows b6_70_psd_chk
    | 71, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 71 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 22 23389562300 QBITS QSHIFT 8 b6_71_fwd b6_71_qRows b6_71_psd_chk
    | 72, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 72 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 13 10010570330 QBITS QSHIFT 8 b6_72_fwd b6_72_qRows b6_72_psd_chk
    | 73, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 73 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 22 1708166 QBITS QSHIFT 8 b6_73_fwd b6_73_qRows b6_73_psd_chk
    | 74, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 74 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 22 863465 QBITS QSHIFT 8 b6_74_fwd b6_74_qRows b6_74_psd_chk
    | 75, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 75 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 72 22 5872176574 QBITS QSHIFT 8 b6_75_fwd b6_75_qRows b6_75_psd_chk
    | 76, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 76 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 48 22 1649233 QBITS QSHIFT 8 b6_76_fwd b6_76_qRows b6_76_psd_chk
    | 77, _ => exact evalBlock_lower_bound_of_packedKronecker hn c hsym 6 64 (fun m => if m / 64 == rootMask6Arr.getD 77 0 then m % 64 else 64) (Or.inr (Or.inr (Or.inr rfl))) 80 23 12326842755 QBITS QSHIFT 8 b6_77_fwd b6_77_qRows b6_77_psd_chk
    | _ + 78, hk => simp [blocks6] at hk; omega
  have hsum : sumListInt (injTuples n 8) (fun φ => certF (inducedMask8 (by omega) c φ)) =
      sumListInt (injTuples n 8) (fun φ => evalBlock block0 (inducedMask8 (by omega) c φ)) +
      sumListInt (injTuples n 8) (fun φ => evalBlock block2 (inducedMask8 (by omega) c φ)) +
      sumListInt (injTuples n 8) (fun φ => evalBlockList blocks4 (inducedMask8 (by omega) c φ)) +
      sumListInt (injTuples n 8) (fun φ => evalBlockList blocks6 (inducedMask8 (by omega) c φ)) := by
    unfold certF; rw [sumListInt_add, sumListInt_add, sumListInt_add]
  rw [hsum]; unfold errTotal
  simp only [Int.natCast_add]
  have hmul : -((err0 : Int) + (err2 : Int) + (sumListNat errs4 id : Int) + (sumListNat errs6 id : Int)) * (falling n 7 : Int) =
      -(err0 : Int) * (falling n 7 : Int) + -(err2 : Int) * (falling n 7 : Int) +
      -(sumListNat errs4 id : Int) * (falling n 7 : Int) + -(sumListNat errs6 id : Int) * (falling n 7 : Int) := by grind
  rw [hmul]; omega

end C89bRamseyK5.Cert
end
