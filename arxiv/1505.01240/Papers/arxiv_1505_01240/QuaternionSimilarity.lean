module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wensheng Cao, "Congruence classes of points
   in quaternionic hyperbolic spaces", arXiv:1505.01240 (v2), https://arxiv.org/abs/1505.01240,
   DOI: https://doi.org/10.1007/s10711-015-0099-z. Original paper copyright (c) 2015 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AxisAngle
public import PaperLib.Algebra.Quaternion.Basic
public import PaperLib.Algebra.Quaternion.RotationCover
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.Quaternion.UnitaryMatrix
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Quaternion Similarity, Spatial Alignment, and Polar Form

Quaternion similarity, real-part product and pure-part angle formulas, simultaneous
unit-quaternion conjugation of triples in $\mathrm{SO}(3)$, one- and two-vector unitary alignment
in $\mathrm{Sp}(m)$, and exponential polar representation of unit quaternions for Wensheng Cao,
*Congruence classes of points in quaternionic hyperbolic spaces* (`arXiv:1505.01240v2`). All
results rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1505_01240.IsSimilar`, `isSimilar_def`, `isSimilar_iff`,
  `isSimilar_iff_exists_unitary`, `isSimilar_refl`, `isSimilar_symm`, `isSimilar_trans`,
  `isSimilar_inv`, `isSimilar_star`, `isSimilar_mul_comm`: quaternion similarity and invariants.
* `Papers.arxiv_1505_01240.re_mul_eq_re_mul_re_add_re_im_mul_im`,
  `re_mul_eq_iff_re_mul_star_eq`, `angle_vecPart_eq_arccos_re_mul_star`,
  `angle_vecPart_eq_arccos_neg_re_mul`: real-part decomposition, conjugate product comparison,
  and angle between pure parts.
* `Papers.arxiv_1505_01240.imDet`, `imDet_def`, `imDet_eq_dot_cross`, `re_mul_mul_sub_rev`,
  `imDet_conj_unitary`, `imDet_eq_iff_re_mul_mul_eq`, `exists_unitary_conj_triple`: imaginary
  triple determinant and simultaneous unit-quaternion conjugation of triples.
* `Papers.arxiv_1505_01240.exists_unitary_mulVec_eq`, `exists_unitary_mulVec_pair_eq`: one- and
  two-vector unitary alignment in $\mathrm{Sp}(m)$.
* `Papers.arxiv_1505_01240.exp_smul_of_isUnitPure`, `exists_exp_polar_of_norm_eq_one`: Euler's
  formula and polar representation of unit quaternions.
-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_1505_01240

/-! ### 1. Basic real-quaternion and Euclidean `ℝ³` helpers -/

private lemma norm_sq_eq_normSq (q : ℍ[ℝ]) : ‖q‖ ^ 2 = Quaternion.normSq q := by
  rw [sq, Quaternion.normSq_eq_norm_mul_self]

private lemma normSq_eq_one_iff_norm_eq_one (q : ℍ[ℝ]) : Quaternion.normSq q = 1 ↔ ‖q‖ = 1 := by
  rw [← norm_sq_eq_normSq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg q], fun h ↦ by rw [h, one_pow]⟩

private lemma norm_inv_smul_eq_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : ‖v‖ ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ hv]

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma norm_sq_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3]; ring

private lemma cross_coord (u v : EuclideanSpace ℝ (Fin 3)) :
    ((WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) : EuclideanSpace ℝ (Fin 3)) 0 =
      u 1 * v 2 - u 2 * v 1) ∧
    ((WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) : EuclideanSpace ℝ (Fin 3)) 1 =
      u 2 * v 0 - u 0 * v 2) ∧
    ((WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) : EuclideanSpace ℝ (Fin 3)) 2 =
      u 0 * v 1 - u 1 * v 0) := by simp [cross_apply]

private lemma norm_sq_cross (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖(WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have hc := cross_coord u v
  rw [norm_sq_fin3, norm_sq_fin3, norm_sq_fin3, inner_fin3, hc.1, hc.2.1, hc.2.2]; ring

private lemma inner_vecPart (a b : ℍ[ℝ]) :
    ⟪a.vecPart, b.vecPart⟫ = a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [inner_fin3]; simp [Quaternion.vecPart_def]

private lemma norm_sq_eq_re_sq_add_norm_vecPart_sq (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + ‖q.vecPart‖ ^ 2 := by
  rw [norm_sq_eq_normSq, Quaternion.normSq_def', norm_sq_fin3]
  simp [Quaternion.vecPart_def]; ring

private lemma unitary_ne_zero (u : unitary ℍ[ℝ]) : (u : ℍ[ℝ]) ≠ 0 := fun h0 ↦
  one_ne_zero (α := ℍ[ℝ]) (by simpa [h0] using (Unitary.coe_mul_star_self u).symm)

private lemma unitary_inv_eq_star (u : unitary ℍ[ℝ]) : (u : ℍ[ℝ])⁻¹ = star (u : ℍ[ℝ]) := by
  have hu : (u : ℍ[ℝ]) * star (u : ℍ[ℝ]) = 1 := Unitary.coe_mul_star_self u
  calc (u : ℍ[ℝ])⁻¹ = (u : ℍ[ℝ])⁻¹ * ((u : ℍ[ℝ]) * star (u : ℍ[ℝ])) := by rw [hu, mul_one]
    _ = star (u : ℍ[ℝ]) := by rw [← mul_assoc, inv_mul_cancel₀ (unitary_ne_zero u), one_mul]

private lemma rotateVec_zero (q : ℍ[ℝ]) : Quaternion.rotateVec q 0 = 0 := by
  simpa using Quaternion.rotateVec_smul q 0 (0 : EuclideanSpace ℝ (Fin 3))

private lemma unitary_conj_eq_mkVec (u : unitary ℍ[ℝ]) (a : ℍ[ℝ]) :
    (u : ℍ[ℝ]) * a * star (u : ℍ[ℝ]) =
      Quaternion.mkVec a.re (Quaternion.rotateVec (u : ℍ[ℝ]) a.vecPart) := by
  have hu : (u : ℍ[ℝ]) * star (u : ℍ[ℝ]) = 1 := Unitary.coe_mul_star_self u
  conv_lhs => rw [show a = (a.re : ℍ[ℝ]) + Quaternion.ofVec a.vecPart by
    ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def, Quaternion.vecPart_def]]
  rw [mul_add, add_mul, ← Quaternion.ofVec_rotateVec,
    show (u : ℍ[ℝ]) * (a.re : ℍ[ℝ]) * star (u : ℍ[ℝ]) = (a.re : ℍ[ℝ]) by
      rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc, hu, Algebra.smul_def, mul_one]; rfl]
  ext <;> simp [Quaternion.ofVec_def, Quaternion.mkVec_def]

private lemma star_unitary_conj_eq_mkVec (u : unitary ℍ[ℝ]) (a : ℍ[ℝ]) :
    star (u : ℍ[ℝ]) * a * (u : ℍ[ℝ]) =
      Quaternion.mkVec a.re (Quaternion.rotateVec (star (u : ℍ[ℝ])) a.vecPart) := by
  simpa [Unitary.coe_star, star_star] using unitary_conj_eq_mkVec (star u) a

private lemma exists_unit_perp (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
  by_cases h0 : v 0 = 0 ∧ v 1 = 0
  · refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, by rw [inner_fin3]; simp [h0.1, h0.2]⟩
    have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [norm_sq_fin3]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))]
  · set w0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-v 1, v 0, 0]
    have hw0_sq : ‖w0‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [norm_sq_fin3]; simp [w0]; ring
    have hw0_ne : ‖w0‖ ≠ 0 := fun h ↦ h0 <| by
      rw [h, zero_pow two_ne_zero] at hw0_sq
      exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
        by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
    refine ⟨‖w0‖⁻¹ • w0, norm_inv_smul_eq_one hw0_ne, ?_⟩
    rw [real_inner_smul_right, inner_fin3]
    simp only [w0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma exists_unitary_rotateVec_eq {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ q : unitary ℍ[ℝ], Quaternion.rotateVec (q : ℍ[ℝ]) u = v := by
  by_cases hant : ⟪u, v⟫ = -1
  · have hsq : ‖v + u‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu, hv, real_inner_comm, hant]; ring
    have hv_eq : v = -u :=
      eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (by nlinarith [norm_nonneg (v + u)]))
    obtain ⟨w, hw, huw⟩ := exists_unit_perp u
    refine ⟨⟨Quaternion.axisAngleQuat w (Real.pi / 2),
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (Quaternion.normSq_axisAngleQuat hw _)⟩, ?_⟩
    rw [Quaternion.rotateVec_axisAngleQuat hw (Real.pi / 2) u,
      show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi, real_inner_comm, huw]
    simp [hv_eq]
  · exact ⟨⟨Quaternion.arcQuat u v,
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (Quaternion.normSq_arcQuat hu hv hant)⟩,
      Quaternion.rotateVec_arcQuat hu hv hant⟩

private lemma exists_unitary_rotateVec_eq_of_norm_eq {u v : EuclideanSpace ℝ (Fin 3)}
    (hnorm : ‖u‖ = ‖v‖) : ∃ q : unitary ℍ[ℝ], Quaternion.rotateVec (q : ℍ[ℝ]) u = v := by
  by_cases hu0 : u = 0
  · subst hu0; rw [norm_zero] at hnorm; exact ⟨1, by simp [norm_eq_zero.mp hnorm.symm]⟩
  · have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0; have hnv : ‖v‖ ≠ 0 := hnorm ▸ hnu
    obtain ⟨q, hq⟩ :=
      exists_unitary_rotateVec_eq (norm_inv_smul_eq_one hnu) (norm_inv_smul_eq_one hnv)
    exact ⟨q, by rw [show u = ‖u‖ • (‖u‖⁻¹ • u) by rw [smul_smul, mul_inv_cancel₀ hnu, one_smul],
      Quaternion.rotateVec_smul, hq, hnorm, smul_smul, mul_inv_cancel₀ hnv, one_smul]⟩

/-! ### 2. Quaternion similarity -/

/-- Two real quaternions `a` and `b` are similar (`a ~ b`) if `b = q * a * q⁻¹` for some `q ≠ 0`. -/
def IsSimilar (a b : ℍ[ℝ]) : Prop := ∃ q : ℍ[ℝ], q ≠ 0 ∧ b = q * a * q⁻¹

/-- Defining equivalence for `IsSimilar`. -/
theorem isSimilar_def (a b : ℍ[ℝ]) : IsSimilar a b ↔ ∃ q : ℍ[ℝ], q ≠ 0 ∧ b = q * a * q⁻¹ := Iff.rfl

/-- Quaternion similarity is equivalent to conjugation by a unit quaternion in `unitary ℍ[ℝ]`. -/
theorem isSimilar_iff_exists_unitary {a b : ℍ[ℝ]} :
    IsSimilar a b ↔ ∃ u : unitary ℍ[ℝ], b = (u : ℍ[ℝ]) * a * star (u : ℍ[ℝ]) := by
  refine ⟨?_, fun ⟨u, h⟩ ↦ ⟨u, unitary_ne_zero u, by rwa [unitary_inv_eq_star u]⟩⟩
  rintro ⟨q, hq, rfl⟩; have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hnsq : Quaternion.normSq (‖q‖⁻¹ • q) = 1 := by
    rw [Quaternion.normSq_smul, inv_pow, ← norm_sq_eq_normSq, inv_mul_cancel₀ (pow_ne_zero 2 hqn)]
  refine ⟨⟨‖q‖⁻¹ • q, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr hnsq⟩, ?_⟩
  rw [Quaternion.inv_def, ← norm_sq_eq_normSq,
    show (⟨‖q‖⁻¹ • q, _⟩ : unitary ℍ[ℝ]).1 = ‖q‖⁻¹ • q from rfl,
    QuaternionAlgebra.star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← sq, inv_pow]

/-- Similarity of real quaternions is characterized by `IsSimilar a b ↔ a.re = b.re ∧ ‖a‖ = ‖b‖`. -/
theorem isSimilar_iff {a b : ℍ[ℝ]} : IsSimilar a b ↔ a.re = b.re ∧ ‖a‖ = ‖b‖ := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, by rw [norm_mul, norm_mul, norm_inv]; field_simp [norm_ne_zero_iff.mpr hq]⟩
    calc a.re = (a * (q⁻¹ * q)).re := by rw [inv_mul_cancel₀ hq, mul_one]
      _ = (q * a * q⁻¹).re := by
        rw [← mul_assoc, QuaternionAlgebra.re_mul_comm (-1 : ℝ) (-1 : ℝ) (a * q⁻¹) q, mul_assoc]
  · rintro ⟨hre, hnorm⟩
    have ha := norm_sq_eq_re_sq_add_norm_vecPart_sq a
    have hb := norm_sq_eq_re_sq_add_norm_vecPart_sq b
    obtain ⟨u, hu⟩ := exists_unitary_rotateVec_eq_of_norm_eq
      (show ‖a.vecPart‖ = ‖b.vecPart‖ by
        rw [hre, hnorm] at ha; nlinarith [norm_nonneg a.vecPart, norm_nonneg b.vecPart])
    exact isSimilar_iff_exists_unitary.mpr
      ⟨u, by rw [unitary_conj_eq_mkVec, hu, hre, Quaternion.mkVec_re_vecPart]⟩

/-- Quaternion similarity is reflexive. -/
theorem isSimilar_refl (a : ℍ[ℝ]) : IsSimilar a a := ⟨1, one_ne_zero, by simp⟩

/-- Quaternion similarity is symmetric. -/
theorem isSimilar_symm {a b : ℍ[ℝ]} (h : IsSimilar a b) : IsSimilar b a :=
  isSimilar_iff.mpr ⟨(isSimilar_iff.mp h).1.symm, (isSimilar_iff.mp h).2.symm⟩

/-- Quaternion similarity is transitive. -/
theorem isSimilar_trans {a b c : ℍ[ℝ]} (hab : IsSimilar a b) (hbc : IsSimilar b c) :
    IsSimilar a c :=
  isSimilar_iff.mpr ⟨(isSimilar_iff.mp hab).1.trans (isSimilar_iff.mp hbc).1,
    (isSimilar_iff.mp hab).2.trans (isSimilar_iff.mp hbc).2⟩

/-- Inversion preserves quaternion similarity. -/
theorem isSimilar_inv {a b : ℍ[ℝ]} (h : IsSimilar a b) : IsSimilar a⁻¹ b⁻¹ := by
  obtain ⟨q, hq, rfl⟩ := h; exact ⟨q, hq, by rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]⟩

/-- Every quaternion is similar to its conjugate. -/
theorem isSimilar_star (a : ℍ[ℝ]) : IsSimilar a (star a) :=
  isSimilar_iff.mpr ⟨by simp, (Quaternion.norm_star a).symm⟩

/-- For any two quaternions `a, b`, `a * b` is similar to `b * a`. -/
theorem isSimilar_mul_comm (a b : ℍ[ℝ]) : IsSimilar (a * b) (b * a) :=
  isSimilar_iff.mpr
    ⟨QuaternionAlgebra.re_mul_comm (-1 : ℝ) (-1 : ℝ) a b, by rw [norm_mul, norm_mul, mul_comm]⟩

/-! ### 3. Real-part decomposition and angle between pure quaternions -/

/-- Real part of a quaternion product satisfies `(a * b).re = a.re * b.re + (a.im * b.im).re`. -/
theorem re_mul_eq_re_mul_re_add_re_im_mul_im (a b : ℍ[ℝ]) :
    (a * b).re = a.re * b.re + (a.im * b.im).re := by
  simp only [QuaternionAlgebra.re_mul, Quaternion.re_im, Quaternion.imI_im,
    Quaternion.imJ_im, Quaternion.imK_im]; ring

/-- For quaternions with matching real parts (`a.re = b.re` and `c.re = d.re`), equality of
`(a * c).re` and `(b * d).re` is equivalent to equality of `(a * star c).re` and `(b * star d).re`.
-/
theorem re_mul_eq_iff_re_mul_star_eq {a b c d : ℍ[ℝ]}
    (hab : a.re = b.re) (hcd : c.re = d.re) :
    (a * c).re = (b * d).re ↔ (a * star c).re = (b * star d).re := by
  have hadd : ∀ x y : ℍ[ℝ], (x * y).re + (x * star y).re = 2 * x.re * y.re := fun x y ↦ by
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]; ring
  have hx := hadd a c; have hy := hadd b d
  rw [hab, hcd] at hx
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For pure quaternions `a, b`, the Euclidean angle between `a.vecPart` and `b.vecPart` equals
`arccos ((a * star b).re / ‖a * b‖)`. -/
theorem angle_vecPart_eq_arccos_re_mul_star {a b : ℍ[ℝ]} (ha_re : a.re = 0) (hb_re : b.re = 0) :
    InnerProductGeometry.angle a.vecPart b.vecPart = Real.arccos ((a * star b).re / ‖a * b‖) := by
  have hnorm : ∀ {q : ℍ[ℝ]}, q.re = 0 → ‖q.vecPart‖ = ‖q‖ := fun {q} hq ↦ by
    have h := norm_sq_eq_re_sq_add_norm_vecPart_sq q
    rw [hq, zero_pow two_ne_zero, zero_add] at h; nlinarith [norm_nonneg q.vecPart, norm_nonneg q]
  rw [InnerProductGeometry.angle, hnorm ha_re, hnorm hb_re, norm_mul, inner_vecPart]
  simp [ha_re, hb_re]

/-- For pure quaternions `a, b`, the Euclidean angle between `a.vecPart` and `b.vecPart` equals
`arccos (-(a * b).re / ‖a * b‖)`. -/
theorem angle_vecPart_eq_arccos_neg_re_mul {a b : ℍ[ℝ]} (ha_re : a.re = 0) (hb_re : b.re = 0) :
    InnerProductGeometry.angle a.vecPart b.vecPart = Real.arccos (-(a * b).re / ‖a * b‖) := by
  rw [angle_vecPart_eq_arccos_re_mul_star ha_re hb_re,
    QuaternionAlgebra.star_eq_neg_of_re_eq_zero hb_re, mul_neg, QuaternionAlgebra.re_neg]

/-! ### 4. Triple determinant and simultaneous `SO(3)` alignment -/

/-- Oriented `3 × 3` determinant formed by the imaginary parts `(imI, imJ, imK)` of three real
quaternions. -/
def imDet (a b c : ℍ[ℝ]) : ℝ :=
  Matrix.det (Matrix.of ![![a.imI, a.imJ, a.imK], ![b.imI, b.imJ, b.imK], ![c.imI, c.imJ, c.imK]])

/-- Defining formula for `imDet`. -/
theorem imDet_def (a b c : ℍ[ℝ]) : imDet a b c = Matrix.det
    (Matrix.of ![![a.imI, a.imJ, a.imK], ![b.imI, b.imJ, b.imK], ![c.imI, c.imJ, c.imK]]) := by rfl

/-- Scalar triple product identity: `imDet a b c = a.vecPart ⬝ᵥ (b.vecPart × c.vecPart)`. -/
theorem imDet_eq_dot_cross (a b c : ℍ[ℝ]) :
    imDet a b c = WithLp.ofLp a.vecPart ⬝ᵥ (WithLp.ofLp b.vecPart ⨯₃ WithLp.ofLp c.vecPart) := by
  rw [imDet_def, Matrix.det_fin_three, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.of_apply, Quaternion.vecPart_def, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- The difference `(a * b * c).re - (c * b * a).re` equals `-2 * imDet a b c`. -/
theorem re_mul_mul_sub_rev (a b c : ℍ[ℝ]) : (a * b * c).re - (c * b * a).re = -2 * imDet a b c := by
  rw [imDet_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma imDet_eq_inner_cross (a b c : ℍ[ℝ]) :
    imDet a b c = ⟪a.vecPart, WithLp.toLp 2 (WithLp.ofLp b.vecPart ⨯₃ WithLp.ofLp c.vecPart)⟫ := by
  rw [imDet_eq_dot_cross, inner_fin3, dotProduct, Fin.sum_univ_three]

/-- Unit-quaternion conjugation preserves `imDet`. -/
theorem imDet_conj_unitary (u : unitary ℍ[ℝ]) (a b c : ℍ[ℝ]) :
    imDet (star (u : ℍ[ℝ]) * a * (u : ℍ[ℝ])) (star (u : ℍ[ℝ]) * b * (u : ℍ[ℝ]))
      (star (u : ℍ[ℝ]) * c * (u : ℍ[ℝ])) = imDet a b c := by
  have hu : Quaternion.normSq (star (u : ℍ[ℝ])) = 1 := by
    rw [Quaternion.normSq_star]; exact (Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2
  rw [star_unitary_conj_eq_mkVec, star_unitary_conj_eq_mkVec, star_unitary_conj_eq_mkVec,
    imDet_eq_inner_cross, imDet_eq_inner_cross, Quaternion.vecPart_mkVec, Quaternion.vecPart_mkVec,
    Quaternion.vecPart_mkVec, ← Quaternion.rotateVec_cross hu, Quaternion.inner_rotateVec hu]

/-- When two triples of real quaternions have matching real parts and pairwise conjugate real
products, equality of `imDet` is equivalent to equality of `(a₁ * a₂ * a₃).re`. -/
theorem imDet_eq_iff_re_mul_mul_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℍ[ℝ]}
    (hre₁ : a₁.re = b₁.re) (hre₂ : a₂.re = b₂.re) (hre₃ : a₃.re = b₃.re)
    (h₁₂ : (a₁ * star a₂).re = (b₁ * star b₂).re)
    (h₁₃ : (a₁ * star a₃).re = (b₁ * star b₃).re)
    (h₂₃ : (a₂ * star a₃).re = (b₂ * star b₃).re) :
    imDet a₁ a₂ a₃ = imDet b₁ b₂ b₃ ↔ (a₁ * a₂ * a₃).re = (b₁ * b₂ * b₃).re := by
  have hsum : ∀ x y z : ℍ[ℝ], (x * y * z).re + (z * y * x).re =
      2 * (x.re * (y * z).re + y.re * (x * z).re + z.re * (x * y).re - 2 * x.re * y.re * z.re) :=
    fun x y z ↦ by
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul]; ring
  have hsum_eq : (a₁ * a₂ * a₃).re + (a₃ * a₂ * a₁).re = (b₁ * b₂ * b₃).re + (b₃ * b₂ * b₁).re := by
    rw [hsum, hsum, hre₁, hre₂, hre₃, (re_mul_eq_iff_re_mul_star_eq hre₁ hre₂).mpr h₁₂,
      (re_mul_eq_iff_re_mul_star_eq hre₁ hre₃).mpr h₁₃,
      (re_mul_eq_iff_re_mul_star_eq hre₂ hre₃).mpr h₂₃]
  have hd_a := re_mul_mul_sub_rev a₁ a₂ a₃; have hd_b := re_mul_mul_sub_rev b₁ b₂ b₃
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma eq_of_cross_ne_zero {b₁ b₂ x y : EuclideanSpace ℝ (Fin 3)}
    (hcross : WithLp.toLp 2 (WithLp.ofLp b₁ ⨯₃ WithLp.ofLp b₂) ≠ 0)
    (h1 : ⟪b₁, x⟫ = ⟪b₁, y⟫) (h2 : ⟪b₂, x⟫ = ⟪b₂, y⟫)
    (h3 : ⟪b₁, WithLp.toLp 2 (WithLp.ofLp b₂ ⨯₃ WithLp.ofLp x)⟫ =
          ⟪b₁, WithLp.toLp 2 (WithLp.ofLp b₂ ⨯₃ WithLp.ofLp y)⟫) : x = y := by
  set d : EuclideanSpace ℝ (Fin 3) := x - y
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (WithLp.ofLp b₁ ⨯₃ WithLp.ofLp b₂)
  have hc := cross_coord b₁ b₂; have hcx := cross_coord b₂ x; have hcy := cross_coord b₂ y
  have hd1 : b₁ 0 * d 0 + b₁ 1 * d 1 + b₁ 2 * d 2 = 0 := by
    rw [← inner_fin3, inner_sub_right, h1, sub_self]
  have hd2 : b₂ 0 * d 0 + b₂ 1 * d 1 + b₂ 2 * d 2 = 0 := by
    rw [← inner_fin3, inner_sub_right, h2, sub_self]
  have hd3 : c 0 * d 0 + c 1 * d 1 + c 2 * d 2 = 0 := by
    rw [inner_fin3, inner_fin3, hcx.1, hcx.2.1, hcx.2.2, hcy.1, hcy.2.1, hcy.2.2] at h3
    rw [hc.1, hc.2.1, hc.2.2]; simp only [d, PiLp.sub_apply]; linarith
  have hlag : ‖d‖ ^ 2 * ‖c‖ ^ 2 =
      (b₁ 0 * d 0 + b₁ 1 * d 1 + b₁ 2 * d 2) ^ 2 * (b₂ 0 ^ 2 + b₂ 1 ^ 2 + b₂ 2 ^ 2) +
      (b₂ 0 * d 0 + b₂ 1 * d 1 + b₂ 2 * d 2) ^ 2 * (b₁ 0 ^ 2 + b₁ 1 ^ 2 + b₁ 2 ^ 2) -
      2 * (b₁ 0 * d 0 + b₁ 1 * d 1 + b₁ 2 * d 2) * (b₂ 0 * d 0 + b₂ 1 * d 1 + b₂ 2 * d 2) *
        (b₁ 0 * b₂ 0 + b₁ 1 * b₂ 1 + b₁ 2 * b₂ 2) +
      (c 0 * d 0 + c 1 * d 1 + c 2 * d 2) ^ 2 := by
    rw [norm_sq_fin3 d, norm_sq_fin3 c, hc.1, hc.2.1, hc.2.2]; ring
  rw [hd1, hd2, hd3] at hlag
  have hd_sq : ‖d‖ ^ 2 = 0 := (mul_eq_zero.mp (by linarith : ‖d‖ ^ 2 * ‖c‖ ^ 2 = 0)).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hcross))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg d]))

private lemma exists_unitary_rotateVec_fix_axis {N u v : EuclideanSpace ℝ (Fin 3)}
    (hN : ‖N‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hNu : ⟪N, u⟫ = 0) (hNv : ⟪N, v⟫ = 0) :
    ∃ q : unitary ℍ[ℝ],
      Quaternion.rotateVec (q : ℍ[ℝ]) N = N ∧ Quaternion.rotateVec (q : ℍ[ℝ]) u = v := by
  set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (WithLp.ofLp N ⨯₃ WithLp.ofLp u)
  have hw : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_cross, hN, hu, hNu]; ring
    nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; norm_num at hw
  have hc := cross_coord N u
  have hNw : ⟪N, w⟫ = 0 := by rw [inner_fin3, hc.1, hc.2.1, hc.2.2]; ring
  have huw : ⟪u, w⟫ = 0 := by rw [inner_fin3, hc.1, hc.2.1, hc.2.2]; ring
  set c : ℝ := ⟪v, u⟫; set s : ℝ := ⟪v, w⟫
  have hcyc : ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪N, WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp x)⟫ = ⟪w, x⟫ := fun x ↦ by
    have hux := cross_coord u x
    rw [inner_fin3, inner_fin3, hux.1, hux.2.1, hux.2.2, hc.1, hc.2.1, hc.2.2]; ring
  have hv_decomp : v = c • u + s • w := by
    refine eq_of_cross_ne_zero hw_ne ?_ ?_ ?_
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hNv, hNu, hNw]; simp
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu, huw, one_pow, mul_one, mul_zero, add_zero, real_inner_comm]
    · have hwu : ⟪w, u⟫ = 0 := (real_inner_comm _ _).trans huw
      rw [hcyc, hcyc, inner_add_right, real_inner_smul_right, real_inner_smul_right, hwu,
        real_inner_self_eq_norm_sq, hw, one_pow, mul_one, mul_zero, zero_add, real_inner_comm]
  have hnormv : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
  rw [hv_decomp, norm_add_sq_real, norm_smul, norm_smul, hu, hw, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, huw] at hnormv
  set z : ℂ := ⟨c, s⟩
  have hznorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; linarith
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  refine ⟨⟨Quaternion.axisAngleQuat N (Complex.arg z / 2),
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (Quaternion.normSq_axisAngleQuat hN _)⟩,
    Quaternion.rotateVec_axisAngleQuat_self hN _, ?_⟩
  rw [Quaternion.rotateVec_axisAngleQuat hN _ u,
    show 2 * (Complex.arg z / 2) = Complex.arg z by ring,
    show Real.cos (Complex.arg z) = c by simpa [z, hznorm] using Complex.cos_arg hz_ne,
    show Real.sin (Complex.arg z) = s by simpa [z, hznorm] using Complex.sin_arg z,
    hNu, zero_smul, smul_zero, add_zero, hv_decomp]

private lemma exists_unitary_rotateVec_pair {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖u₁‖ = ‖v₁‖) (h2 : ‖u₂‖ = ‖v₂‖) (h12 : ⟪u₁, u₂⟫ = ⟪v₁, v₂⟫) :
    ∃ q : unitary ℍ[ℝ],
      Quaternion.rotateVec (q : ℍ[ℝ]) u₁ = v₁ ∧ Quaternion.rotateVec (q : ℍ[ℝ]) u₂ = v₂ := by
  by_cases hu1 : u₁ = 0
  · subst hu1; rw [norm_zero] at h1; obtain ⟨q, hq⟩ := exists_unitary_rotateVec_eq_of_norm_eq h2
    exact ⟨q, by rw [norm_eq_zero.mp h1.symm, rotateVec_zero], hq⟩
  · obtain ⟨q₁, hq₁⟩ := exists_unitary_rotateVec_eq_of_norm_eq h1
    have hq₁_norm := (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q₁.2
    set u₂' := Quaternion.rotateVec (q₁ : ℍ[ℝ]) u₂
    have hu2'_norm : ‖u₂'‖ = ‖v₂‖ := by rw [Quaternion.norm_rotateVec hq₁_norm, h2]
    have hu2'_inner : ⟪v₁, u₂'⟫ = ⟪v₁, v₂⟫ :=
      (congrArg (⟪·, u₂'⟫) hq₁.symm).trans ((Quaternion.inner_rotateVec hq₁_norm u₁ u₂).trans h12)
    have hv1_ne : ‖v₁‖ ≠ 0 := h1 ▸ norm_ne_zero_iff.mpr hu1
    set N : EuclideanSpace ℝ (Fin 3) := ‖v₁‖⁻¹ • v₁
    have hN : ‖N‖ = 1 := norm_inv_smul_eq_one hv1_ne
    set p : EuclideanSpace ℝ (Fin 3) := u₂' - ⟪N, u₂'⟫ • N
    set p' : EuclideanSpace ℝ (Fin 3) := v₂ - ⟪N, v₂⟫ • N
    have hN_eq : ⟪N, u₂'⟫ = ⟪N, v₂⟫ := by simp only [N, real_inner_smul_left, hu2'_inner]
    have hN_orth : ∀ x : EuclideanSpace ℝ (Fin 3), ⟪N, x - ⟪N, x⟫ • N⟫ = 0 := fun x ↦ by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN]; simp
    have hdecomp : ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖x‖ ^ 2 = ‖x - ⟪N, x⟫ • N‖ ^ 2 + ⟪N, x⟫ ^ 2 := fun x ↦ by
      have horth : ⟪x - ⟪N, x⟫ • N, N⟫ = 0 := by rw [real_inner_comm]; exact hN_orth x
      conv_lhs => rw [show x = (x - ⟪N, x⟫ • N) + ⟪N, x⟫ • N by abel]
      rw [norm_add_sq_real, norm_smul, hN, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, horth]; ring
    have hp1 : ‖u₂'‖ ^ 2 = ‖p‖ ^ 2 + ⟪N, u₂'⟫ ^ 2 := hdecomp u₂'
    have hp2 : ‖v₂‖ ^ 2 = ‖p'‖ ^ 2 + ⟪N, v₂⟫ ^ 2 := hdecomp v₂
    have hp_norm : ‖p‖ = ‖p'‖ := by
      rw [hu2'_norm, hN_eq] at hp1; nlinarith [norm_nonneg p, norm_nonneg p']
    by_cases hp0 : p = 0
    · have hp'0 : p' = 0 := norm_eq_zero.mp (by simpa [hp0] using hp_norm.symm)
      exact ⟨q₁, hq₁, by change u₂' = v₂; rw [sub_eq_zero.mp hp0, sub_eq_zero.mp hp'0, hN_eq]⟩
    · have hnp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0; have hnp' : ‖p'‖ ≠ 0 := hp_norm ▸ hnp
      obtain ⟨q₂, hq₂N, hq₂p⟩ := exists_unitary_rotateVec_fix_axis hN
        (norm_inv_smul_eq_one hnp) (norm_inv_smul_eq_one hnp')
        (by rw [real_inner_smul_right, hN_orth, mul_zero])
        (by rw [real_inner_smul_right, hN_orth, mul_zero])
      refine ⟨q₂ * q₁, by rw [Submonoid.coe_mul, Quaternion.rotateVec_mul, hq₁,
        show v₁ = ‖v₁‖ • N by simp [N, smul_smul, mul_inv_cancel₀ hv1_ne],
        Quaternion.rotateVec_smul, hq₂N], ?_⟩
      rw [Submonoid.coe_mul, Quaternion.rotateVec_mul]
      change Quaternion.rotateVec (q₂ : ℍ[ℝ]) u₂' = v₂
      rw [show u₂' = p + ⟪N, u₂'⟫ • N by simp [p], Quaternion.rotateVec_add,
        Quaternion.rotateVec_smul, show Quaternion.rotateVec (q₂ : ℍ[ℝ]) p = p' by
          rw [show p = ‖p‖ • (‖p‖⁻¹ • p) by rw [smul_smul, mul_inv_cancel₀ hnp, one_smul],
            Quaternion.rotateVec_smul, hq₂p, hp_norm, smul_smul, mul_inv_cancel₀ hnp', one_smul],
        hq₂N, hN_eq, sub_add_cancel]

private lemma eq_proj_of_cross_eq_zero {x y : EuclideanSpace ℝ (Fin 3)}
    (hxy : WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp y) = 0) (hx : x ≠ 0) :
    y = (⟪x, y⟫ / ‖x‖ ^ 2) • x := by
  have hcross_sq : ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 = 0 := by
    rw [← norm_sq_cross, hxy, norm_zero, zero_pow two_ne_zero]
  have hdiff : ‖y - (⟪x, y⟫ / ‖x‖ ^ 2) • x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm x y]; field_simp [norm_ne_zero_iff.mpr hx]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - (⟪x, y⟫ / ‖x‖ ^ 2) • x)]))

private lemma cross_eq_zero_of_gram_eq {x y x' y' : EuclideanSpace ℝ (Fin 3)}
    (hnx : ‖x‖ = ‖x'‖) (hny : ‖y‖ = ‖y'‖) (hxy : ⟪x, y⟫ = ⟪x', y'⟫)
    (h0 : WithLp.toLp 2 (WithLp.ofLp x' ⨯₃ WithLp.ofLp y') = 0) :
    WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp y) = 0 := by
  set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp y)
  have hsq : ‖w‖ ^ 2 = 0 := by
    rw [norm_sq_cross, hnx, hny, hxy, ← norm_sq_cross, h0, norm_zero, zero_pow two_ne_zero]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])

private lemma align_triple_of_cross_ne {a₁ a₂ a₃ b₁ b₂ b₃ : EuclideanSpace ℝ (Fin 3)}
    (hn1 : ‖a₁‖ = ‖b₁‖) (hn2 : ‖a₂‖ = ‖b₂‖)
    (hi12 : ⟪a₁, a₂⟫ = ⟪b₁, b₂⟫) (hi13 : ⟪a₁, a₃⟫ = ⟪b₁, b₃⟫) (hi23 : ⟪a₂, a₃⟫ = ⟪b₂, b₃⟫)
    (hdt : ⟪a₁, WithLp.toLp 2 (WithLp.ofLp a₂ ⨯₃ WithLp.ofLp a₃)⟫ =
      ⟪b₁, WithLp.toLp 2 (WithLp.ofLp b₂ ⨯₃ WithLp.ofLp b₃)⟫)
    (hcross : WithLp.toLp 2 (WithLp.ofLp b₁ ⨯₃ WithLp.ofLp b₂) ≠ 0) :
    ∃ q : unitary ℍ[ℝ], Quaternion.rotateVec (q : ℍ[ℝ]) a₁ = b₁ ∧
      Quaternion.rotateVec (q : ℍ[ℝ]) a₂ = b₂ ∧ Quaternion.rotateVec (q : ℍ[ℝ]) a₃ = b₃ := by
  obtain ⟨q, hq1, hq2⟩ := exists_unitary_rotateVec_pair hn1 hn2 hi12
  have hqn := (Quaternion.mem_unitary_iff_normSq_eq_one _).mp q.2
  refine ⟨q, hq1, hq2, eq_of_cross_ne_zero hcross
    ((congrArg (⟪·, _⟫) hq1.symm).trans ((Quaternion.inner_rotateVec hqn a₁ a₃).trans hi13))
    ((congrArg (⟪·, _⟫) hq2.symm).trans ((Quaternion.inner_rotateVec hqn a₂ a₃).trans hi23)) ?_⟩
  calc ⟪b₁, WithLp.toLp 2 (WithLp.ofLp b₂ ⨯₃ WithLp.ofLp (Quaternion.rotateVec (q : ℍ[ℝ]) a₃))⟫
      = ⟪Quaternion.rotateVec (q : ℍ[ℝ]) a₁,
          WithLp.toLp 2 (WithLp.ofLp (Quaternion.rotateVec (q : ℍ[ℝ]) a₂) ⨯₃
            WithLp.ofLp (Quaternion.rotateVec (q : ℍ[ℝ]) a₃))⟫ := by rw [hq1, hq2]
    _ = ⟪b₁, WithLp.toLp 2 (WithLp.ofLp b₂ ⨯₃ WithLp.ofLp b₃)⟫ := by
          rw [← Quaternion.rotateVec_cross hqn, Quaternion.inner_rotateVec hqn, hdt]

private lemma exists_unitary_rotateVec_triple {u₁ u₂ u₃ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖u₁‖ = ‖v₁‖) (h2 : ‖u₂‖ = ‖v₂‖) (h3 : ‖u₃‖ = ‖v₃‖)
    (h12 : ⟪u₁, u₂⟫ = ⟪v₁, v₂⟫) (h13 : ⟪u₁, u₃⟫ = ⟪v₁, v₃⟫) (h23 : ⟪u₂, u₃⟫ = ⟪v₂, v₃⟫)
    (hdet : ⟪u₁, WithLp.toLp 2 (WithLp.ofLp u₂ ⨯₃ WithLp.ofLp u₃)⟫ =
            ⟪v₁, WithLp.toLp 2 (WithLp.ofLp v₂ ⨯₃ WithLp.ofLp v₃)⟫) :
    ∃ q : unitary ℍ[ℝ], Quaternion.rotateVec (q : ℍ[ℝ]) u₁ = v₁ ∧
      Quaternion.rotateVec (q : ℍ[ℝ]) u₂ = v₂ ∧ Quaternion.rotateVec (q : ℍ[ℝ]) u₃ = v₃ := by
  by_cases h12c : WithLp.toLp 2 (WithLp.ofLp v₁ ⨯₃ WithLp.ofLp v₂) ≠ 0
  · exact align_triple_of_cross_ne h1 h2 h12 h13 h23 hdet h12c
  by_cases h13c : WithLp.toLp 2 (WithLp.ofLp v₁ ⨯₃ WithLp.ofLp v₃) ≠ 0
  · have hanti : ∀ x y z : EuclideanSpace ℝ (Fin 3),
        ⟪x, WithLp.toLp 2 (WithLp.ofLp z ⨯₃ WithLp.ofLp y)⟫ =
          -⟪x, WithLp.toLp 2 (WithLp.ofLp y ⨯₃ WithLp.ofLp z)⟫ := fun x y z ↦ by
      have h1' := cross_coord z y; have h2' := cross_coord y z
      rw [inner_fin3, inner_fin3, h1'.1, h1'.2.1, h1'.2.2, h2'.1, h2'.2.1, h2'.2.2]; ring
    obtain ⟨q, hq1, hq3, hq2⟩ := align_triple_of_cross_ne h1 h3 h13 h12
      (by rw [real_inner_comm u₂ u₃, real_inner_comm v₂ v₃, h23])
      (by rw [hanti u₁ u₂ u₃, hanti v₁ v₂ v₃, hdet]) h13c
    exact ⟨q, hq1, hq2, hq3⟩
  by_cases h23c : WithLp.toLp 2 (WithLp.ofLp v₂ ⨯₃ WithLp.ofLp v₃) ≠ 0
  · have hcyc : ∀ x y z : EuclideanSpace ℝ (Fin 3),
        ⟪y, WithLp.toLp 2 (WithLp.ofLp z ⨯₃ WithLp.ofLp x)⟫ =
          ⟪x, WithLp.toLp 2 (WithLp.ofLp y ⨯₃ WithLp.ofLp z)⟫ := fun x y z ↦ by
      have h1' := cross_coord z x; have h2' := cross_coord y z
      rw [inner_fin3, inner_fin3, h1'.1, h1'.2.1, h1'.2.2, h2'.1, h2'.2.1, h2'.2.2]; ring
    obtain ⟨q, hq2, hq3, hq1⟩ := align_triple_of_cross_ne h2 h3 h23
      (by rw [real_inner_comm u₁ u₂, real_inner_comm v₁ v₂, h12])
      (by rw [real_inner_comm u₁ u₃, real_inner_comm v₁ v₃, h13])
      (by rw [hcyc u₁ u₂ u₃, hcyc v₁ v₂ v₃, hdet]) h23c
    exact ⟨q, hq1, hq2, hq3⟩
  push Not at h12c h13c h23c
  have hcol : ∀ {x y x' y' : EuclideanSpace ℝ (Fin 3)}, ‖x‖ = ‖x'‖ → ‖y‖ = ‖y'‖ →
      ⟪x, y⟫ = ⟪x', y'⟫ → WithLp.toLp 2 (WithLp.ofLp x' ⨯₃ WithLp.ofLp y') = 0 → x' ≠ 0 →
      ∀ {q : unitary ℍ[ℝ]}, Quaternion.rotateVec (q : ℍ[ℝ]) x = x' →
        Quaternion.rotateVec (q : ℍ[ℝ]) y = y' := by
    intro x y x' y' hnx hny hxy h0 hx' q hqx
    have hx : x ≠ 0 := fun h0' ↦ hx' (norm_eq_zero.mp (by rw [← hnx, h0', norm_zero]))
    rw [eq_proj_of_cross_eq_zero (cross_eq_zero_of_gram_eq hnx hny hxy h0) hx,
      Quaternion.rotateVec_smul, hqx, hxy, hnx, ← eq_proj_of_cross_eq_zero h0 hx']
  by_cases hv1 : v₁ ≠ 0
  · obtain ⟨q, hq1⟩ := exists_unitary_rotateVec_eq_of_norm_eq h1
    exact ⟨q, hq1, hcol h1 h2 h12 h12c hv1 hq1, hcol h1 h3 h13 h13c hv1 hq1⟩
  · push Not at hv1; have hu1 : u₁ = 0 := norm_eq_zero.mp (by rw [h1, hv1, norm_zero])
    by_cases hv2 : v₂ ≠ 0
    · obtain ⟨q, hq2⟩ := exists_unitary_rotateVec_eq_of_norm_eq h2
      exact ⟨q, by rw [hu1, hv1, rotateVec_zero], hq2, hcol h2 h3 h23 h23c hv2 hq2⟩
    · push Not at hv2; have hu2 : u₂ = 0 := norm_eq_zero.mp (by rw [h2, hv2, norm_zero])
      obtain ⟨q, hq3⟩ := exists_unitary_rotateVec_eq_of_norm_eq h3
      exact ⟨q, by rw [hu1, hv1, rotateVec_zero], by rw [hu2, hv2, rotateVec_zero], hq3⟩

/-- **Simultaneous unit-quaternion conjugation for triples**: two triples `(a₁, a₂, a₃)` and
`(b₁, b₂, b₃)` of real quaternions are simultaneously conjugate by a unit quaternion `u`
(`star u * aᵢ * u = bᵢ`) if they have matching real parts, norms, pairwise inner products
`(aᵢ * star aⱼ).re`, and matching imaginary triple determinant `imDet`. -/
theorem exists_unitary_conj_triple {a₁ a₂ a₃ b₁ b₂ b₃ : ℍ[ℝ]}
    (hre₁ : a₁.re = b₁.re) (hre₂ : a₂.re = b₂.re) (hre₃ : a₃.re = b₃.re)
    (hn₁ : ‖a₁‖ = ‖b₁‖) (hn₂ : ‖a₂‖ = ‖b₂‖) (hn₃ : ‖a₃‖ = ‖b₃‖)
    (h₁₂ : (a₁ * star a₂).re = (b₁ * star b₂).re)
    (h₁₃ : (a₁ * star a₃).re = (b₁ * star b₃).re)
    (h₂₃ : (a₂ * star a₃).re = (b₂ * star b₃).re)
    (hdet : imDet a₁ a₂ a₃ = imDet b₁ b₂ b₃) :
    ∃ u : unitary ℍ[ℝ], star (u : ℍ[ℝ]) * a₁ * (u : ℍ[ℝ]) = b₁ ∧
      star (u : ℍ[ℝ]) * a₂ * (u : ℍ[ℝ]) = b₂ ∧ star (u : ℍ[ℝ]) * a₃ * (u : ℍ[ℝ]) = b₃ := by
  have hvn : ∀ {x y : ℍ[ℝ]}, x.re = y.re → ‖x‖ = ‖y‖ → ‖x.vecPart‖ = ‖y.vecPart‖ := by
    intro x y hre hn
    have hx := norm_sq_eq_re_sq_add_norm_vecPart_sq x
    have hy := norm_sq_eq_re_sq_add_norm_vecPart_sq y
    rw [hre, hn] at hx; nlinarith [norm_nonneg x.vecPart, norm_nonneg y.vecPart]
  have hvi : ∀ {x y x' y' : ℍ[ℝ]}, x.re = x'.re → y.re = y'.re →
      (x * star y).re = (x' * star y').re → ⟪x.vecPart, y.vecPart⟫ = ⟪x'.vecPart, y'.vecPart⟫ := by
    intro x y x' y' hx hy hxy; rw [inner_vecPart, inner_vecPart]
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] at hxy
    linarith [show x.re * y.re = x'.re * y'.re by rw [hx, hy]]
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_unitary_rotateVec_triple
    (hvn hre₁ hn₁) (hvn hre₂ hn₂) (hvn hre₃ hn₃)
    (hvi hre₁ hre₂ h₁₂) (hvi hre₁ hre₃ h₁₃) (hvi hre₂ hre₃ h₂₃)
    (by rwa [← imDet_eq_inner_cross, ← imDet_eq_inner_cross])
  have hc : ∀ {x y : ℍ[ℝ]}, x.re = y.re → Quaternion.rotateVec (q : ℍ[ℝ]) x.vecPart = y.vecPart →
      star ((star q : unitary ℍ[ℝ]) : ℍ[ℝ]) * x * ((star q : unitary ℍ[ℝ]) : ℍ[ℝ]) = y :=
    fun {x y} hre hrot ↦ by
      rw [star_unitary_conj_eq_mkVec (star q) x, Unitary.coe_star, star_star, hrot, hre,
        Quaternion.mkVec_re_vecPart]
  exact ⟨star q, hc hre₁ hq1, hc hre₂ hq2, hc hre₃ hq3⟩

/-! ### 5. One-vector and two-vector unitary alignment in `Sp(m)` -/

private lemma star_dotProduct_self_eq_zero_iff {m : ℕ} (v : Fin m → ℍ[ℝ]) :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ funext fun i ↦ Quaternion.normSq_eq_zero.mp ?_, fun h ↦ by simp [h]⟩
  rw [TauCeti.star_dotProduct_self_quaternion, ← Quaternion.coe_zero, Quaternion.coe_inj] at hv
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Quaternion.normSq_nonneg).mp hv i
    (Finset.mem_univ i)

private lemma star_mulVec_dotProduct_mulVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (hA : A ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ])) (x y : Fin m → ℍ[ℝ]) :
    star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, hA.1, Matrix.vecMul_one]

private lemma exists_unitary_single_of_ne_zero {k : ℕ} {r : Fin (k + 1) → ℍ[ℝ]} (hr : r ≠ 0) :
    let x : PiLp 2 fun _ : Fin (k + 1) ↦ ℍ[ℝ] := WithLp.toLp 2 r
    ∃ U : unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]),
      U.1 *ᵥ Pi.single (0 : Fin (k + 1)) 1 = ‖x‖⁻¹ • r ∧
      (star U).1 *ᵥ r = ‖x‖ • Pi.single (0 : Fin (k + 1)) 1 := by
  intro x; have hnx : ‖x‖ ≠ 0 := fun h0 ↦ hr (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
  obtain ⟨U, hU⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (k + 1))
    (norm_inv_smul_eq_one hnx)
  have hU_vec : U.1 *ᵥ Pi.single (0 : Fin (k + 1)) 1 = ‖x‖⁻¹ • r := by
    simpa [TauCeti.quaternionUnitaryIsometry_apply] using congrArg WithLp.ofLp hU
  exact ⟨U, hU_vec, by rw [show r = ‖x‖ • (‖x‖⁻¹ • r) by rw [smul_smul, mul_inv_cancel₀ hnx,
    one_smul], Matrix.mulVec_smul, ← hU_vec, Matrix.mulVec_mulVec, Unitary.coe_star, U.2.1,
    Matrix.one_mulVec]⟩

private lemma lp_norm_eq_of_star_dotProduct_eq {m : ℕ} {r z : Fin m → ℍ[ℝ]}
    (h : star r ⬝ᵥ r = star z ⬝ᵥ z) :
    ‖(WithLp.toLp 2 r : PiLp 2 fun _ : Fin m ↦ ℍ[ℝ])‖ =
      ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin m ↦ ℍ[ℝ])‖ := by
  have hx := TauCeti.star_dotProduct_self_ofLp (WithLp.toLp 2 r : PiLp 2 fun _ : Fin m ↦ ℍ[ℝ])
  have hy := TauCeti.star_dotProduct_self_ofLp (WithLp.toLp 2 z : PiLp 2 fun _ : Fin m ↦ ℍ[ℝ])
  have hsq := Quaternion.coe_inj.mp (hx.symm.trans (h.trans hy))
  nlinarith [norm_nonneg (WithLp.toLp 2 r : PiLp 2 fun _ : Fin m ↦ ℍ[ℝ]),
    norm_nonneg (WithLp.toLp 2 z : PiLp 2 fun _ : Fin m ↦ ℍ[ℝ])]

/-- **One-vector unitary alignment in `Sp(m)`**: if `r, z : Fin m → ℍ[ℝ]` satisfy
`star r ⬝ᵥ r = star z ⬝ᵥ z`, then there exists `A ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ])` with
`A *ᵥ r = z`. -/
theorem exists_unitary_mulVec_eq {m : ℕ} {r z : Fin m → ℍ[ℝ]} (h : star r ⬝ᵥ r = star z ⬝ᵥ z) :
    ∃ A ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]), A *ᵥ r = z := by
  cases m with
  | zero => exact ⟨1, one_mem _, funext fun i ↦ i.elim0⟩
  | succ k =>
    by_cases hr : r = 0
    · subst hr; exact ⟨1, one_mem _, by simp [(star_dotProduct_self_eq_zero_iff z).mp
        (by simpa using h.symm)]⟩
    · have hz : z ≠ 0 := fun h0 ↦ hr ((star_dotProduct_self_eq_zero_iff r).mp (by simp [h, h0]))
      have hny : ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (k + 1) ↦ ℍ[ℝ])‖ ≠ 0 :=
        fun h0 ↦ hz (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
      obtain ⟨U, _, hUstar⟩ := exists_unitary_single_of_ne_zero hr
      obtain ⟨V, hV_vec, _⟩ := exists_unitary_single_of_ne_zero hz
      exact ⟨V.1 * (star U).1, mul_mem V.2 (star U).2, by rw [← Matrix.mulVec_mulVec, hUstar,
        Matrix.mulVec_smul, hV_vec, lp_norm_eq_of_star_dotProduct_eq h, smul_smul,
        mul_inv_cancel₀ hny, one_smul]⟩

/-- **Two-vector unitary alignment in `Sp(m)`**: if `r, s, z, w : Fin m → ℍ[ℝ]` have matching
quaternionic Hermitian Gram matrices (`star r ⬝ᵥ r = star z ⬝ᵥ z`, `star s ⬝ᵥ s = star w ⬝ᵥ w`,
and `star s ⬝ᵥ r = star w ⬝ᵥ z`), then there exists `A ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ])`
with `A *ᵥ r = z` and `A *ᵥ s = w`. -/
theorem exists_unitary_mulVec_pair_eq {m : ℕ} {r s z w : Fin m → ℍ[ℝ]}
    (hrr : star r ⬝ᵥ r = star z ⬝ᵥ z) (hss : star s ⬝ᵥ s = star w ⬝ᵥ w)
    (hsr : star s ⬝ᵥ r = star w ⬝ᵥ z) :
    ∃ A ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]), A *ᵥ r = z ∧ A *ᵥ s = w := by
  cases m with
  | zero => exact ⟨1, one_mem _, funext fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩
  | succ k =>
    by_cases hr : r = 0
    · subst hr; obtain ⟨A, hA, hAs⟩ := exists_unitary_mulVec_eq hss
      exact ⟨A, hA, by simp [(star_dotProduct_self_eq_zero_iff z).mp (by simpa using hrr.symm)],
        hAs⟩
    · have hz : z ≠ 0 := fun h0 ↦ hr ((star_dotProduct_self_eq_zero_iff r).mp (by simp [hrr, h0]))
      have hxy_norm := lp_norm_eq_of_star_dotProduct_eq hrr
      have hny : ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (k + 1) ↦ ℍ[ℝ])‖ ≠ 0 :=
        fun h0 ↦ hz (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
      obtain ⟨U, _, hUstar_r⟩ := exists_unitary_single_of_ne_zero hr
      obtain ⟨V, hV_vec, hVstar_z⟩ := exists_unitary_single_of_ne_zero hz
      set s' : Fin (k + 1) → ℍ[ℝ] := (star U).1 *ᵥ s
      set w' : Fin (k + 1) → ℍ[ℝ] := (star V).1 *ᵥ w
      have h0_eq : s' 0 = w' 0 := by
        have hEq : star s' ⬝ᵥ ((star U).1 *ᵥ r) = star w' ⬝ᵥ ((star V).1 *ᵥ z) :=
          (star_mulVec_dotProduct_mulVec (star U).2 s r).trans
            (hsr.trans (star_mulVec_dotProduct_mulVec (star V).2 w z).symm)
        rw [hUstar_r, hVstar_z] at hEq
        simp only [dotProduct_smul, dotProduct_single, mul_one, Pi.star_apply, hxy_norm] at hEq
        simpa using congrArg star (smul_right_injective ℍ[ℝ] hny hEq)
      have htail : star (fun i : Fin k ↦ s' i.succ) ⬝ᵥ (fun i : Fin k ↦ s' i.succ) =
          star (fun i : Fin k ↦ w' i.succ) ⬝ᵥ (fun i : Fin k ↦ w' i.succ) := by
        have htot : star s' ⬝ᵥ s' = star w' ⬝ᵥ w' :=
          (star_mulVec_dotProduct_mulVec (star U).2 s s).trans
            (hss.trans (star_mulVec_dotProduct_mulVec (star V).2 w w).symm)
        simp only [dotProduct, Fin.sum_univ_succ, Pi.star_apply] at htot ⊢
        rw [h0_eq] at htot; exact add_left_cancel htot
      obtain ⟨B, hB, hBst⟩ := exists_unitary_mulVec_eq htail
      let D : unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) :=
        Matrix.unitaryProdBlockSucc ℍ[ℝ] k (1, ⟨B, hB⟩)
      have hD_e0 : D.1 *ᵥ Pi.single (0 : Fin (k + 1)) 1 = Pi.single (0 : Fin (k + 1)) 1 := by
        funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
          simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hD_s' : D.1 *ᵥ s' = w' := by
        funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h0_eq]
        · simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hBst j
      refine ⟨V.1 * D.1 * (star U).1, mul_mem (mul_mem V.2 D.2) (star U).2,
        by rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUstar_r,
          Matrix.mulVec_smul, hD_e0, Matrix.mulVec_smul, hV_vec, hxy_norm, smul_smul,
          mul_inv_cancel₀ hny, one_smul], ?_⟩
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change V.1 *ᵥ (D.1 *ᵥ s') = w; rw [hD_s']
      change V.1 *ᵥ ((star V).1 *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, Unitary.coe_star, V.2.2, Matrix.one_mulVec]

/-! ### 6. Exponential polar representation of unit quaternions -/

/-- Euler's formula in `ℍ[ℝ]`: for every unit pure quaternion `I` (`I.re = 0` and `I.normSq = 1`)
and real angle `θ`, `NormedSpace.exp (θ • I) = ↑(Real.cos θ) + Real.sin θ • I`. -/
theorem exp_smul_of_isUnitPure {I : ℍ[ℝ]} (hI : I.IsUnitPure) (θ : ℝ) :
    NormedSpace.exp (θ • I) = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • I := by
  let f : ℂ →ₐ[ℝ] ℍ[ℝ] := Complex.liftAux I (by rw [← sq]; exact hI.sq_eq_neg_one)
  have hf_I : f Complex.I = I := Complex.liftAux_apply_I I _
  have halg : ∀ r : ℝ, algebraMap ℝ ℍ[ℝ] r = (r : ℍ[ℝ]) := fun _ ↦ rfl
  have hexp : f (NormedSpace.exp ((θ : ℂ) * Complex.I)) = NormedSpace.exp (θ • I) := by
    rw [show θ • I = f ((θ : ℂ) * Complex.I) by
      rw [map_mul, show (θ : ℂ) = algebraMap ℝ ℂ θ from rfl, AlgHom.commutes, hf_I, halg,
        Quaternion.coe_mul_eq_smul]]
    exact NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional _
  rw [← hexp, ← congrFun Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, map_add, map_mul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show ((Real.cos θ : ℝ) : ℂ) = algebraMap ℝ ℂ (Real.cos θ) from rfl,
    show ((Real.sin θ : ℝ) : ℂ) = algebraMap ℝ ℂ (Real.sin θ) from rfl,
    AlgHom.commutes, AlgHom.commutes, hf_I, halg, halg, Quaternion.coe_mul_eq_smul]

/-- **Polar / exponential representation of unit quaternions**: every unit quaternion `ν`
(`‖ν‖ = 1`) can be written as `NormedSpace.exp (θ • I) = ↑(Real.cos θ) + Real.sin θ • I` for some
`θ ∈ [0, π]` and unit pure quaternion `I` (`I.IsUnitPure`). -/
theorem exists_exp_polar_of_norm_eq_one {ν : ℍ[ℝ]} (hν : ‖ν‖ = 1) :
    ∃ (θ : ℝ) (I : ℍ[ℝ]), θ ∈ Set.Icc 0 Real.pi ∧ I.IsUnitPure ∧
      ν = NormedSpace.exp (θ • I) ∧ ν = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • I := by
  have hdef := Quaternion.normSq_def' ν; rw [(normSq_eq_one_iff_norm_eq_one ν).mpr hν] at hdef
  set θ : ℝ := Real.arccos ν.re
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos : Real.cos θ = ν.re := Real.cos_arccos
    (by nlinarith [sq_nonneg ν.imI, sq_nonneg ν.imJ, sq_nonneg ν.imK])
    (by nlinarith [sq_nonneg ν.imI, sq_nonneg ν.imJ, sq_nonneg ν.imK])
  have hsin : Real.sin θ = Real.sqrt (ν.imI ^ 2 + ν.imJ ^ 2 + ν.imK ^ 2) := by
    rw [Real.sin_arccos]; congr 1; linarith
  by_cases him0 : ν.im = 0
  · have hI : ν.imI = 0 := by simpa using congrArg QuaternionAlgebra.imI him0
    have hJ : ν.imJ = 0 := by simpa using congrArg QuaternionAlgebra.imJ him0
    have hK : ν.imK = 0 := by simpa using congrArg QuaternionAlgebra.imK him0
    have hunit : Quaternion.IsUnitPure (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := Quaternion.isUnitPure_basisI
    have hν_eq : ν = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by
      rw [hcos, hsin]; simp only [hI, hJ, hK, zero_pow two_ne_zero, add_zero, Real.sqrt_zero,
        zero_smul]; ext <;> simp [hI, hJ, hK]
    exact ⟨θ, ⟨0, 1, 0, 0⟩, hθ_mem, hunit, (exp_smul_of_isUnitPure hunit θ ▸ hν_eq), hν_eq⟩
  · have him_nsq_pos : 0 < ν.imI ^ 2 + ν.imJ ^ 2 + ν.imK ^ 2 :=
      lt_of_le_of_ne (by positivity) fun h0 ↦ him0 <| by
        ext <;> simp [show ν.imI = 0 by nlinarith [sq_nonneg ν.imI, sq_nonneg ν.imJ],
          show ν.imJ = 0 by nlinarith [sq_nonneg ν.imJ, sq_nonneg ν.imK],
          show ν.imK = 0 by nlinarith [sq_nonneg ν.imI, sq_nonneg ν.imK]]
    have hsin_pos : 0 < Real.sin θ := hsin ▸ Real.sqrt_pos.mpr him_nsq_pos
    set I : ℍ[ℝ] := (Real.sin θ)⁻¹ • ν.im
    have hI_unit : I.IsUnitPure := Quaternion.isUnitPure_iff.mpr ⟨by simp [I], by
      rw [Quaternion.normSq_smul, inv_pow, hsin, Real.sq_sqrt him_nsq_pos.le,
        Quaternion.normSq_def']
      simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im,
        zero_pow two_ne_zero, zero_add]; exact inv_mul_cancel₀ him_nsq_pos.ne'⟩
    have hν_eq : ν = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • I := by
      rw [show Real.sin θ • I = ν.im by simp [I, smul_smul, mul_inv_cancel₀ hsin_pos.ne'], hcos]
      exact (Quaternion.re_add_im ν).symm
    exact ⟨θ, I, hθ_mem, hI_unit, (exp_smul_of_isUnitPure hI_unit θ ▸ hν_eq), hν_eq⟩

end Papers.arxiv_1505_01240
