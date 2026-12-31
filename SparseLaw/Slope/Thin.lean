module

public import SparseLaw.Slope.Compound
public import SparseLaw.Slightly.SurvivalBounds

@[expose] public section


/-! # Conditioning and thinning the two lists at zero width

All measures are on finite real marks. Only nonnegativity is used in
identifying the zero atom. No integrability of the mark is required.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Survival
open PoissonLaw Stationary
local notation "E" => ENNReal.ofReal

variable {r d : ℝ≥0} {s q : ℝ} {a z : RealLaw}

structure Split (s : ℝ) (a z : RealLaw) : Prop where
  pos : 0 < s
  le : s ≤ 1
  active : ∀ᵐ y ∂z.law, 0 < y
  law : a.law = E (1-s) • Measure.dirac 0 + E s • z.law

lemma normalize {m : Measure ℝ} {u : ℝ} (hu : 0 < u) (e : m univ = E u) :
    ∃ b : RealLaw, m = E u • b.law := by
  have h := (ENNReal.ofReal_pos.mpr hu).ne'
  have p : IsProbabilityMeasure ((E u)⁻¹ • m) := by
    constructor
    rw [smul_apply,smul_eq_mul,e,ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top]
  refine ⟨⟨_,p⟩,?_⟩
  change m = E u • ((E u)⁻¹ • m)
  rw [smul_smul, ENNReal.mul_inv_cancel h ENNReal.ofReal_ne_top,one_smul]

lemma split_exists (ha : ∀ᵐ y ∂a.law, 0 ≤ y) (nz : a.law ≠ Measure.dirac 0) :
    ∃ s z, Split s a z := by
  let S := ({0} : Set ℝ)ᶜ
  have ms : MeasurableSet S := (measurableSet_singleton _).compl
  have p : a.law S ≠ 0 := by
    intro h
    have f : (fun x : ℝ => x) =ᵐ[a.law] (fun _ => 0) := ae_iff.mpr h
    apply nz
    simpa [Measure.map_const] using (Measure.map_congr f)
  have s0 : 0 < a.law.real S := ENNReal.toReal_pos p (measure_ne_top _ _)
  have e : (a.law.restrict S) univ = E (a.law.real S) := by simp
  obtain ⟨b,h⟩ := normalize s0 e
  refine ⟨_,b,s0,measureReal_le_one,?_,?_⟩
  · have H : ∀ᵐ x ∂a.law.restrict S, 0 < x := by
      filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem ms] with x hx hy
      exact lt_of_le_of_ne hx (Ne.symm hy)
    rw [h,ae_iff,smul_apply,smul_eq_mul,mul_eq_zero] at H
    exact ae_iff.mpr (H.resolve_left (ENNReal.ofReal_pos.mpr s0).ne')
  · have l : 1 - a.law.real S = a.law.real {0} := by
      rw [show a.law.real S = _ from probReal_compl_eq_one_sub (measurableSet_singleton (0:ℝ))]
      ring
    rw [← h,l,ofReal_measureReal,← Measure.restrict_singleton,Measure.restrict_add_restrict_compl
      (measurableSet_singleton (0:ℝ))]

lemma Split.atom (h : Split s a z) : a.law {0} = E (1-s) := by
  have e : z.law {0} = 0 := measure_mono_null (show {0} ⊆ {x : ℝ | ¬ 0 < x} by simp)
    (ae_iff.mp h.active)
  rw [h.law]; simp [e]

/-- A projection of a live vector may itself vanish. Thinning only
uses the mixture identity, not the sign of the projected variable. -/
theorem thin_mixture (p : 0 < s) (l : s ≤ 1)
    (h : a.law = E (1-s) • Measure.dirac 0 + E s • z.law) (d : ℝ≥0) (v : ℝ) :
    (mixture d v a).law = (compound (d*s.toNNReal) d v z).law := by
  have cf (t : ℝ) : charFun a.law t = ↑(1-s) + ↑s*charFun z.law t := by
    have i := (wave_int (μ := Measure.dirac 0) t).smul_measure (ENNReal.ofReal_ne_top (r := 1-s))
    have j := (wave_int (μ := z.law) t).smul_measure (ENNReal.ofReal_ne_top (r := s))
    rw [h,charFun_apply_real,integral_add_measure i j, integral_smul_measure,
      integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr l),
      ENNReal.toReal_ofReal p.le, ← charFun_apply_real (μ := z.law),Complex.real_smul,Complex.real_smul]
    simp
  change (compound d d v a).law = _
  apply Measure.ext_of_charFun
  funext t
  rw [compound_wave, compound_wave, cf,NNReal.coe_mul, Real.coe_toNNReal _ p.le]
  push_cast
  congr 2
  ring

theorem Split.thin (h : Split s a z) (d : ℝ≥0) (v : ℝ) :
    (mixture d v a).law = (compound (d*s.toNNReal) d v z).law :=
  thin_mixture h.pos h.le h.law d v

/-- Remaining input mass from counts at least j, with rate r and divisor d. -/
def tail (r d : ℝ≥0) (z : RealLaw) (j : ℕ) :=
  Measure.sum fun n => block r d 0 z (n+j)

lemma tail_succ (r d : ℝ≥0) (z : RealLaw) (j : ℕ) :
    tail r d z j = block r d 0 z j + tail r d z (j+1) := by
  ext S ms
  rw [tail,Measure.sum_apply_of_countable,tsum_eq_zero_add' CompleteLattice.summable,
    add_apply,tail,Measure.sum_apply_of_countable,zero_add]
  congr 1
  apply tsum_congr
  intro n
  rw [show n+1+j = n+(j+1) by omega]

lemma block_zero (r d : ℝ≥0) (z : RealLaw) :
    block r d 0 z 0 = E (Real.exp (-r)) • Measure.dirac 0 := by
  have e : inputSum d 0 0 = fun _ => 0 := by ext; simp [inputSum,PoissonMoments.input]
  simp [block,e,poissonMeasure_singleton_eq,poissonWeight,Measure.map_const]

lemma input_split (r d : ℝ≥0) (z : RealLaw) :
    (compound r d 0 z).law = E (Real.exp (-r)) • Measure.dirac 0 + tail r d z 1 := by
  exact (tail_succ r d z 0).trans (by rw [block_zero])

lemma tail_pos (hd : 0 < (d:ℝ)) (hz : ∀ᵐ y ∂z.law, 0 < y) (r : ℝ≥0) :
    ∀ᵐ x ∂tail r d z 1, 0 < x := by
  have H : ∀ᵐ w ∂iidLaw z, ∀ i, 0 < w i :=
    ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable
      (p := fun y => 0 < y) (by rw [iidLaw,infinitePi_eval]; exact hz)
  apply Measure.ae_sum_iff.mpr
  intro n
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (measurable_inputSum d 0 _).aemeasurable measurableSet_Ioi]
  filter_upwards [H] with w hw
  simp only [inputSum,PoissonMoments.input,zero_add]
  exact div_pos (Finset.sum_pos (fun i _ => hw i) (by simp)) hd

lemma input_nn (d : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) (ha : ∀ᵐ y ∂a.law, 0 ≤ y) :
    ∀ᵐ u ∂(mixture d v a).law, 0 ≤ u := by
  have b : ∀ᵐ u ∂(mixture d v a).law, v ≤ u :=
    PoissonMoments.mixture_ge d v (fun i => measurable_pi_apply i) fun i =>
      ae_of_ae_map (measurable_pi_apply i).aemeasurable (p := fun y => 0 ≤ y)
        (by rw [iidLaw, infinitePi_eval]; exact ha)
  exact b.mono fun _ e => hv.trans e

lemma input_atom (F : Fixed d q 0 a.law) (hq : 0 < q) :
    (mixture d 0 a).law {0} = a.law {0} := by
  let m := (mixture d 0 a).law
  have h := input_nn d le_rfl F.nonneg
  have e : message q ⁻¹' {0} =ᵐ[m.prod m] univ ×ˢ ({0} : Set ℝ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
      with p i j
    have v : 0 < q + p.1*p.2 := by positivity
    simp [message,div_eq_zero_iff,v.ne']
  have b : (m.prod m).map (message q) = a.law := F.equation
  conv_rhs => rw [← b,Measure.map_apply (measurable_message q) (measurableSet_singleton _),
    measure_congr e,Measure.prod_prod,measure_univ,one_mul]

theorem Split.survival (h : Split s a z) (F : Fixed d q 0 a.law) (hd : 0 < (d:ℝ)) (hq : 0 < q) :
    s = 1 - Real.exp (-(d*s)) := by
  have l := input_atom F hq
  have e : tail (d*s.toNNReal) d z 1 {0} = 0 :=
    measure_mono_null (show {0} ⊆ {x : ℝ | ¬ 0 < x} by simp) (ae_iff.mp (tail_pos hd h.active _))
  rw [h.thin,input_split,h.atom] at l
  simp only [add_apply,smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_singleton _),
    mul_one,e,add_zero,NNReal.coe_mul,Real.coe_toNNReal _ h.pos.le] at l
  have v := congrArg ENNReal.toReal l
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal (sub_nonneg.mpr h.le)] at v
  linarith

lemma tail_mass {m : Measure ℝ} {b : RealLaw} (h : Split s a z) (l : b.law = E (1-s) • Measure.dirac 0 + m) :
    m univ = E s := by
  have j := (congrArg (fun μ : Measure ℝ => μ univ) l.symm).trans (show b.law univ = a.law univ by simp)
  replace j := j.trans (congrArg (fun μ : Measure ℝ => μ univ) h.law)
  simp only [add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one] at j
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp j

lemma cancel_zero {α : Type*} [MeasurableSpace α] [Zero α] {m n : Measure α} {x : ℝ}
    (e : E x • Measure.dirac (0:α) + m = E x • Measure.dirac 0 + n) : m = n := by
  ext A
  have i := congrArg (fun μ : Measure α => μ A) e
  simp only [add_apply] at i
  simp only [smul_apply, smul_eq_mul] at i
  exact (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp i

lemma cancel_scale {α : Type*} [MeasurableSpace α] {m n : Measure α} (hs : 0 < s) (e : E s • m = E s • n) : m = n := by
  ext A
  have i := congrArg (fun μ : Measure α => μ A) e
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top).mp i

theorem Split.positive_inputs (h : Split s a z) (hd : 0 < (d:ℝ))
    (eq : s = 1 - Real.exp (-(d*s))) :
    ∃ b : RealLaw, Split s (mixture d 0 a) b ∧ tail (d*s.toNNReal) d z 1 = E s • b.law := by
  have l := (h.thin d 0).trans (input_split _ _ _)
  rw [NNReal.coe_mul,Real.coe_toNNReal _ h.pos.le,
    show Real.exp (-(d*s)) = 1-s by linarith] at l
  obtain ⟨b,t⟩ := normalize h.pos (tail_mass h l)
  refine ⟨b,⟨h.pos,h.le,?_,by rw [l,t]⟩,t⟩
  have p := tail_pos hd h.active (d*s.toNNReal)
  rw [t,ae_iff,smul_apply,smul_eq_mul,mul_eq_zero] at p
  exact ae_iff.mpr (p.resolve_left (ENNReal.ofReal_pos.mpr h.pos).ne')

theorem Split.inputs (h : Split s a z) (F : Fixed d q 0 a.law) (hd : 0 < (d:ℝ)) (hq : 0 < q) :
    ∃ b : RealLaw, Split s (mixture d 0 a) b ∧ tail (d*s.toNNReal) d z 1 = E s • b.law :=
  h.positive_inputs hd (h.survival F hd hq)

end SparseLaw.Slope.Survival
