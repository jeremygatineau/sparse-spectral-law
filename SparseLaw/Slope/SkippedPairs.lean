module

public import SparseLaw.Slope.SkippedCompare
public import SparseLaw.Slope.WeakMarks

@[expose] public section


/-! # Perturbations from the two one-mark cases

Compare the mass and discard the cases with extra marks before
comparing the laws of the surviving mark and of the length. The
same estimate handles the signed and the squared operator.
-/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace SparseLaw.Slope.LogInsert.Skipped
open PoissonLaw

def triple (j : Bool) (z : ℝ × ℝ) : Residual :=
  if j then ((z.1,0),z.2) else ((0,z.1),z.2)

lemma triple_meas (j : Bool) : Measurable (triple j) := by
  unfold triple
  cases j <;> simp <;> fun_prop

def twoCases (μ ν : RealLaw) (f : Residual → ℝ) :=
  2/3 * ((∫ z, f (triple true z) ∂μ.law.prod ν.law) + ∫ z, f (triple false z) ∂μ.law.prod ν.law)

structure Approx (P : Skipped) (μ ν : RealLaw) (e : ℝ) : Prop where
  marks : ∀ᵐ x ∂μ.law, 0 ≤ x
  factors : ∀ᵐ x ∂ν.law, 0 ≤ x
  error : ∀ {K : ℝ}, 0 ≤ K → ∀ f : Residual → ℝ, Measurable f →
    (∀ z, 0 ≤ z.1.1 → 0 ≤ z.1.2 → |f z| ≤ K) →
    |(∫ z, f z ∂P.μ) - twoCases μ ν f| ≤ K*e

variable {P R : Skipped} {μ ν μ' ν' : RealLaw} {e K : ℝ} {f : Test}

structure Perturb (P R : Skipped) (e : ℝ) : Prop where
  pos : 0 ≤ e
  degree : Rel e P.d R.d
  price : Rel e P.q R.q
  laws : ∃ μ ν μ' ν', P.Approx μ ν e ∧ R.Approx μ' ν' 0 ∧
    Close μ.law μ'.law e ∧ Close ν.law ν'.law e

/-- One bounded observable of a residual triple, with a common
multiplicative comparison for the parameters, both sums and length. -/
structure Reading (A B : ℝ) where
  run : Skipped → Residual → ℝ
  measurable : ∀ P, Measurable (run P)
  nn : 0 ≤ A
  le : A ≤ B
  bound : ∀ P z, 0 ≤ z.1.1 → 0 ≤ z.1.2 → |run P z| ≤ A
  change : ∀ {P R e z y}, Match P R e z y → |run P z - run R y| ≤ B*e

variable {A B : ℝ}

def term (P : Skipped) (i : Bool) (k : Reading A B) := k.run P ∘ triple i

lemma estimate (P : Skipped) (i : Bool) (k : Reading A B)
    (z : ℝ × ℝ) (p : 0 ≤ z.1) : |P.term i k z| ≤ A := by
  cases i
  · exact k.bound P (triple false z) le_rfl p
  · exact k.bound P (triple true z) p le_rfl

lemma integrate (P : Skipped) (i : Bool) (k : Reading A B)
    (m : ∀ᵐ x ∂μ.law, 0 ≤ x) (ν : RealLaw) : Integrable (P.term i k) (μ.law.prod ν.law) := by
  refine .of_bound ((k.measurable P).comp (triple_meas i)).aestronglyMeasurable (A) ?_
  exact (Measure.quasiMeasurePreserving_fst.ae m).mono fun z p => P.estimate i k z p

lemma triple_change (k : Reading A B) (i : Bool) (p : 0 ≤ e)
    (d : Rel e P.d R.d) (q : Rel e P.q R.q) (x y : ℝ × ℝ)
    (m : Rel e x.1 y.1) (g : Rel e x.2 y.2) :
    |P.term i k x - R.term i k y| ≤ B*e := by
  apply k.change
  cases i
  · exact ⟨p,d,q,Rel.refl p le_rfl,m,g⟩
  · exact ⟨p,d,q,m,Rel.refl p le_rfl,g⟩

lemma compare_term (k : Reading A B) (i : Bool) (p : 0 ≤ e)
    (d : Rel e P.d R.d) (q : Rel e P.q R.q)
    (a : P.Approx μ ν e) (b : R.Approx μ' ν' 0)
    (m : Close μ.law μ'.law e) (g : Close ν.law ν'.law e) :
    |(∫ z, P.term i k z ∂μ.law.prod ν.law) -
      ∫ z, R.term i k z ∂μ'.law.prod ν'.law| ≤ 3*B*e := by
  have h := k.nn.trans k.le
  have one : |(∫ z, P.term i k z ∂μ.law.prod ν.law) -
      ∫ z, R.term i k z ∂μ.law.prod ν.law| ≤ B*e := by
    rw [← integral_sub (P.integrate i k a.marks ν) (R.integrate i k a.marks ν),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B*e) ?_).trans_eq (by simp)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.marks,
      Measure.quasiMeasurePreserving_snd.ae a.factors] with z v w
    exact triple_change k i p d q z z (Rel.refl p v) (Rel.refl p w)
  have two := m.prod g a.marks b.marks a.factors b.factors
    (by positivity : 0 ≤ B) (f := R.term i k)
    ((k.measurable R).comp (triple_meas i))
    (fun z l _ => (R.estimate i k z l).trans k.le)
    (fun r t => triple_change k i t (Rel.refl t R.dp.le) (Rel.refl t R.qp.le))
  exact (abs_sub_le _ _ _).trans ((add_le_add one two).trans_eq (by ring))

theorem Perturb.evaluate (h : Perturb P R e) (k : Reading A B) :
    |(∫ z, k.run P z ∂P.μ) - ∫ z, k.run R z ∂R.μ| ≤ (4*B+A)*e := by
  obtain ⟨μ,ν,μ',ν',a,b,m,g⟩ := h.laws
  have l := a.error k.nn _ (k.measurable P) (k.bound P)
  have r := b.error k.nn _ (k.measurable R) (k.bound R)
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at r
  have t (i : Bool) := compare_term k i h.pos h.degree h.price a b m g
  have v := (Probe.sum_error (t true) (t false)).1
  rw [r]
  refine (abs_sub_le _ _ _).trans ((add_le_add l (show _ ≤ 2/3*(3*B*e+3*B*e) from ?_)).trans_eq ?_)
  · unfold twoCases
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2/3)]
    exact mul_le_mul_of_nonneg_left v (by norm_num)
  · ring

def observe (P : Skipped) (j : Bool) (f : Test) (u : ℝ) :=
  ∫ z, P.entry j f u z ∂P.μ

lemma observe_L (P : Skipped) (f : Test) (u : ℝ) :
    P.observe false f u = P.branch.L f u := (P.signed _ _).symm

lemma observe_J (P : Skipped) (f : Test) (u : ℝ) :
    P.observe true f u = P.branch.J f u := (P.two _ _).symm

theorem Perturb.compare (h : Perturb P R e) (k : Bounded K f) (j : Bool) (u : ℝ) :
    |P.observe j f u - R.observe j f u| ≤ 114*K*e := by
  have p := k.nn
  let w : Reading (2*K) (28*K) :=
    ⟨fun P => P.entry j f u,fun P => P.measured _ _ _,by positivity,by linarith,
      fun _ _ => entry_bound k j u,fun h => h.estimate k j u⟩
  exact (h.evaluate w).trans_eq (by ring)

end SparseLaw.Slope.LogInsert.Skipped
