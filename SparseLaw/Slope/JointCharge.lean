module

public import SparseLaw.Slope.JointLaw

@[expose] public section


/-! # The decrease of a functional of the coupling

The cut at the child has law π and the remaining cut has the updated
law. Against the log difference at one cut, the contribution from the
other cut depends only on its two marginals. Thus the edge comparison
is a difference of two values of the same bounded functional.
-/
open MeasureTheory ProbabilityTheory Filter Set
open Real (log)
open scoped NNReal ENNReal
noncomputable section
namespace SparseLaw.Slope.Joint
open PoissonLaw Stationary

def occ (d x y : ℝ) := x*y/(d+x*y)
def contrast (d : ℝ) (x y : Mark) := occ d x.1 y.1 - occ d x.2 y.2
def delta (x : Mark) := log x.1 - log x.2
def term (d : ℝ) (v : Mark × Mark) := contrast d v.1 v.2 * delta v.1
def cost (d : ℝ) (v : Mark × Mark) := term d v.swap - term d v

def charge (d : ℝ≥0) (q : ℝ) (e : Cut) := cost d (step d q e.1,e.2)

@[fun_prop] lemma mterm (d : ℝ) : Measurable (term d) := by unfold term contrast delta occ; fun_prop
@[fun_prop] lemma mcost (d : ℝ) : Measurable (cost d) := ((mterm _).comp measurable_swap).sub (mterm _)
@[fun_prop] lemma mcharge (d : ℝ≥0) (q : ℝ) : Measurable (charge d q) :=
  (mcost _).comp (((mstep _ _).comp measurable_fst).prodMk measurable_snd)

variable {d : ℝ≥0} {q : ℝ} {a c : RealLaw} (π σ : Coupling a c)
  (hd : 0 < (d:ℝ)) (hq : 0 < q) (A : Fixed d q 0 a.law) (C : Fixed d q 0 c.law)
  (ia : Integrable log a.law) (ic : Integrable log c.law)

def potential (d : ℝ≥0) (π : Coupling a c) := ∫ v, term d v ∂π.law.prod π.law
def size (a c : RealLaw) := (∫ x, |log x| ∂a.law) + ∫ y, |log y| ∂c.law

lemma occ_range {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    occ d x y ∈ Icc (0:ℝ) 1 := by
  unfold occ
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_left hd.le)⟩

lemma bounded {d : ℝ} (hd : 0 < d) {x y : Mark} (hx : Good x) (hy : Good y) :
    |term d (x,y)| ≤ |log x.1| + |log x.2| := by
  obtain ⟨i,j⟩ := occ_range hd hx.1 hy.1
  obtain ⟨l,m⟩ := occ_range hd hx.2.1 hy.2.1
  have e : |contrast d x y| ≤ 1 := by unfold contrast; exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold term
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) e).trans (abs_sub _ _)

include hd ia ic in
lemma term_integral : Integrable (term d) (π.law.prod σ.law) ∧
    |∫ v, term d v ∂π.law.prod σ.law| ≤ size a c := by
  have u : Integrable (fun x : Mark => |log x.1|) π.law :=
    (integrable_map_measure (μ := π.law) (show Measurable (fun t : ℝ => |log t|) by fun_prop).aestronglyMeasurable measurable_fst.aemeasurable).mp (by rw [π.left]; exact ia.abs)
  have v : Integrable (fun x : Mark => |log x.2|) π.law :=
    (integrable_map_measure (μ := π.law) (show Measurable (fun t : ℝ => |log t|) by fun_prop).aestronglyMeasurable measurable_snd.aemeasurable).mp (by rw [π.right]; exact ic.abs)
  have g := (u.add v).comp_fst σ.law
  have e : ∀ᵐ w ∂π.law.prod σ.law, ‖term d w‖ ≤ |log w.1.1| + |log w.1.2| := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae π.flags,
      Measure.quasiMeasurePreserving_snd.ae σ.flags] with w i j using bounded hd i j
  refine ⟨g.mono' (mterm _).aestronglyMeasurable e,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le g e).trans_eq ?_
  rw [integral_fun_fst,probReal_univ,one_smul,integral_add' u v,size,← π.left,← π.right,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop)]

include hd in
lemma inside_term {x : Mark} (hx : Good x) :
    (∫ y, term d (x,y) ∂σ.law) =
      ((∫ y, occ d x.1 y ∂a.law) - ∫ y, occ d x.2 y ∂c.law) * delta x := by
  have u : Integrable (fun y : Mark => occ d x.1 y.1) σ.law := by
    refine .of_bound (by apply Measurable.aestronglyMeasurable; unfold occ; fun_prop) 1 (σ.flags.mono fun y hy => ?_)
    have h := occ_range hd hx.1 hy.1
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have v : Integrable (fun y : Mark => occ d x.2 y.2) σ.law := by
    refine .of_bound (by apply Measurable.aestronglyMeasurable; unfold occ; fun_prop) 1 (σ.flags.mono fun y hy => ?_)
    have h := occ_range hd hx.2.1 hy.2.1
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  simp only [term,contrast]
  rw [integral_mul_const,integral_sub u v,← σ.left,← σ.right,
    integral_map measurable_fst.aemeasurable (by apply Measurable.aestronglyMeasurable; unfold occ; fun_prop),
    integral_map measurable_snd.aemeasurable (by apply Measurable.aestronglyMeasurable; unfold occ; fun_prop)]

include hd ia ic in
lemma cross_term : (∫ w, term d w ∂π.law.prod σ.law) = potential d π := by
  rw [potential,integral_prod _ (term_integral π σ hd ia ic).1,
    integral_prod _ (term_integral π π hd ia ic).1]
  refine integral_congr_ae (π.flags.mono fun x hx => ?_)
  exact (inside_term σ hd hx).trans (inside_term π hd hx).symm

include hd ia ic in
lemma pair_cost : Integrable (cost d) (σ.law.prod π.law) ∧
    (∫ w, cost d w ∂σ.law.prod π.law) = potential d π - potential d σ := by
  have u : Integrable (fun w : Mark × Mark => term d w.swap) (σ.law.prod π.law) := (term_integral π σ hd ia ic).1.swap
  have v := (term_integral σ π hd ia ic).1
  refine ⟨u.sub v,?_⟩
  unfold cost
  rw [integral_sub u v,integral_prod_swap,cross_term π σ hd ia ic,cross_term σ π hd ia ic]

include hd hq A C ia ic in
theorem decrease :
    Integrable (incident (charge d q)) (root d π.law) ∧
    (∫ w, incident (charge d q) w ∂root d π.law) =
      d * (potential d π - potential d (π.next hd hq A C)) := by
  let g := Prod.map (step d q) (id : Mark → Mark)
  have mg : Measurable g := (mstep d q).prodMap measurable_id
  have e : ((root d π.law).prod π.law).map g = (π.next hd hq A C).law.prod π.law := by
    rw [show g = Prod.map (step d q) (id : Mark → Mark) from rfl,
      ← Measure.map_prod_map _ _ (mstep d q) measurable_id,Measure.map_id]
    rfl
  have h := pair_cost π (π.next hd hq A C) hd ia ic
  rw [← e] at h
  refine (delete (mcharge d q)
    ((integrable_map_measure h.1.1 mg.aemeasurable).mp h.1)).imp_right (fun i => ?_)
  exact i.trans (congrArg ((d:ℝ)*·) ((integral_map mg.aemeasurable h.1.1).symm.trans h.2))

end SparseLaw.Slope.Joint
