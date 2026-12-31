module

public import SparseLaw.Slope.ConditionalJetAbsorb
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section


/-! # Comparison with the mean-one fixed point at zero width

Freeze at zero. Only the positive-width variable needs a fourth moment;
the realization at zero originally comes with a second moment.
-/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slightly.ConditionalJet.Parameters
open Stationary.Tree AmplitudeEdge

structure Initial (P : Parameters) (Z : Forest Label → ℝ) : Prop where
  meas : Measurable Z
  mem : MemLp Z 2 P.env
  mean : (∫ z, Z z ∂P.env) = 1
  nn : ∀ᵐ z ∂P.env, 0 ≤ Z z
  eq : Z =ᵐ[P.env] P.step Z

lemma at_zero (P : Parameters) (Z : Forest Label → ℝ) : P.iterate 0 0 Z = P.step Z := by
  ext
  simp [iterate,raw,step,update]

theorem endpoint (D : ℝ≥0) (cap : 1 < (D:ℝ)) {M : ℝ} (m : 1 ≤ M) :
    ∃ L > (0:ℝ), ∀ (P : Parameters), P.d ≤ D → ∀ x ∈ widths D,
    ∀ t ∈ Icc (0:ℝ) (2*x), ∀ (Y Z : Forest Label → ℝ), Initial P Z →
    Measurable Y → (∀ᵐ z ∂P.env, 0 ≤ Y z) → (∫ z, Y z ∂P.env) = 1 →
    Y =ᵐ[P.env] P.iterate x t Y → MemLp Y (4:ℕ) P.env → lpNorm Y (4:ℕ) P.env ≤ M →
    lpNorm (Y-Z) 2 P.env ≤ L*x := by
  obtain ⟨τ,p,_,c⟩ := nonlinear D cap M
  have mp := zero_lt_one.trans_le m
  have a := side_nn D true 2
  have b := budget_nn D 4 2
  have dp := zero_lt_one.trans cap
  let C := priceBound D 1 * ((sideCost D true 2+1)*M) + 2*((budget D 4 2+1)*(M^2*M))
  have cp : 0 < C := by unfold C priceBound; positivity
  refine ⟨C/τ,by positivity,?_⟩
  intro P d x hx t ht Y Z h f y z e i j
  have k := i.mono_exponent (by norm_num : ((2:ℕ):ENNReal) ≤ (4:ℕ))
  have r := (lpNorm_mono_nat (by omega : 2 ≤ 4) i).trans j
  have v := P.cross_norm d (by omega : 1 ≤ 2) f f i k
  have s := P.sum_norm d (by omega : 1 ≤ 2) true f k
  have l : (0:ℝ) ∈ widths D := ⟨le_rfl,by positivity⟩
  have u := c P d 0 l 0 le_rfl (by simpa using p.le) Y Z f h.meas y h.nn
    (z.trans h.mean.symm) (by simpa using i) h.mem (by simpa using j)
  have B := P.shift_bound d hx l ht.1 le_rfl y
  have q := P.two_terms (by norm_num : (1:ENNReal) ≤ (2:ℕ))
    ((P.iterate_meas f).sub (P.iterate_meas f))
    (s.1.const_smul (priceBound D 1 * |x-0|)) v.1 (abs_nonneg _) B
  have x0 := hx.1
  have t0 := ht.1
  have pb : 0 ≤ priceBound D 1 := by unfold priceBound; positivity
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,sub_zero,sub_zero,
    abs_of_nonneg x0,abs_of_nonneg t0,abs_of_nonneg (by positivity : 0 ≤ priceBound D 1*x)] at q
  have shift : lpNorm (P.iterate x t Y - P.iterate 0 0 Y) 2 P.env ≤ C*x := by
    have J := (s.2.trans (mul_le_mul_of_nonneg_left r (by positivity)))
    have V := v.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg j 2) r lpNorm_nonneg (by positivity))
      (by simpa using add_nonneg b zero_le_one))
    have H := q.trans (add_le_add (mul_le_mul_of_nonneg_left J (by positivity))
      (mul_le_mul ht.2 V lpNorm_nonneg (by positivity)))
    norm_num at H
    refine H.trans_eq ?_
    unfold C
    ring
  have S : MemLp (P.iterate 0 0 Y) 2 P.env := by
    have iY : MemLp Y 2 P.env := by simpa using k
    let Y' : P.oneMean := ⟨iY.toLp _,(integral_congr_ae iY.coeFn_toLp).trans z⟩
    rw [at_zero]
    have A := (P.step_mem Y').comp_measurePreserving (root P.law)
    have B' : ⇑Y'.val =ᵐ[P.env] Y := iY.coeFn_toLp
    exact A.ae_eq ((P.sum_congr true B').mono fun w hw => congrArg (P.gain 0 (split w).1 * ·) hw)
  have Z' : MemLp (P.iterate 0 0 Z) 2 P.env := by rw [at_zero]; exact h.mem.ae_eq h.eq
  have E : (P.iterate 0 0 Y - P.iterate 0 0 Z) + (P.iterate x t Y - P.iterate 0 0 Y)
      =ᵐ[P.env] Y-Z := by
    rw [P.at_zero Z]
    filter_upwards [e,h.eq] with w g j'
    simp only [Pi.add_apply,Pi.sub_apply,g,j']
    abel
  have T := (lpNorm_add_le (S.sub Z') (g := P.iterate x t Y - P.iterate 0 0 Y)
    (by norm_num : (1:ENNReal) ≤ 2)).trans (add_le_add u shift)
  rw [← toReal_eLpNorm,eLpNorm_congr_ae E,toReal_eLpNorm] at T
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [T]

end SparseLaw.Slightly.ConditionalJet.Parameters
