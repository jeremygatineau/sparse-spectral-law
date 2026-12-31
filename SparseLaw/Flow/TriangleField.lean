module

public import SparseLaw.Flow.TriangleRow
public import SparseLaw.Flow.AtomLog

@[expose] public section


/-! # Comparison of two stationary fields with the same monomer weight

The symmetric gradient comparison is nonnegative at each row. The budget
cancels the common full-message logarithm. The remaining terms, except for
the diagonal price, are antisymmetric under reversal. -/
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
namespace SparseLaw.Flow
open Stationary.Tree
variable {d : ℝ≥0} {q r η : ℝ} {x y : Env → ℝ}

def logDiff (x y : Env → ℝ) (u : Env) := log (x u) - log (y u)

def charge (d : ℝ≥0) (x y : Env → ℝ) (e : Edge) :=
  (occ d x e - occ d y e) * (logDiff x y e.2 - logDiff x y e.1)

def comparison (d : ℝ≥0) (q r η : ℝ) (x y : Env → ℝ) (w : Star) :=
  (diag d q η x w - diag d r η y w) *
    (log q - log r + (logDiff x y (pack w.swap) - logDiff x y (pack w))) +
    incident (charge d x y) w

def point (d : ℝ≥0) (q η : ℝ) (x : Env → ℝ) (w : Star) : Tri :=
  (diag d q η x w, occ d x (cut w 0))

private lemma edge_log (S : Solution d q η x) (he : 0 < η) :
    ∀ᵐ w ∂roots d, ∀ i ∈ Finset.range w.1.1,
      0 < occ d x (cut w i) ∧ Slightly.slope (occ d x (cut w i)) =
      2*log (full d q η x w) + log (x (cut w i).2) - log (x (cut w i).1) - log d := by
  have h : ∀ᵐ e ∂edges d, 0 < x e.1 ∧ 0 < x e.2 ∧ occ d x e < 1 ∧
      occ d x e * (1-occ d x e) = endpoint d x e * endpoint d x e.swap / d := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S.pos he),
      Measure.quasiMeasurePreserving_snd.ae (S.pos he),S.occ_mem,S.product]
      with e a b c k using ⟨a,b,c.2,k⟩
  filter_upwards [ae_cut h,S.cavity] with w H K i hi
  obtain ⟨a,b,c,k⟩ := H i hi
  have hd := S.hd
  have l := sub_pos.mpr c
  refine ⟨div_pos (mul_pos a b) (add_pos hd (mul_pos a b)),?_⟩
  rw [Slightly.slope,k,(K i hi).1,endpoint,endpoint,occ_swap,Prod.fst_swap,
    log_div (by positivity) hd.ne',log_mul (by positivity) (by positivity),
    log_mul a.ne' l.ne',log_mul b.ne' l.ne']
  ring

private lemma diag_log (S : Solution d q η x) (he : 0 < η) :
    ∀ᵐ w ∂roots d, Slightly.slope (diag d q η x w) =
      log q + log (full d q η x w) + log (x (pack w.swap)) := by
  have P : MeasurePreserving Prod.swap (roots d) (roots d) := ⟨measurable_swap,Measure.prod_swap⟩
  filter_upwards [S.diag_product,S.full_pos he,
    P.quasiMeasurePreserving.ae ((S.full_pos he).and S.eqn)] with w h a k
  change 0 < full d q η x w.swap ∧ x (pack w.swap) = _ at k
  rw [Slightly.slope,h,k.2,log_mul (mul_pos S.hq a).ne' k.1.ne',log_mul S.hq.ne' a.ne']

theorem comparison_lower (S : Solution d q η x) (T : Solution d r η y) (he : 0 < η) :
    ∀ᵐ w ∂roots d, 0 ≤ comparison d q r η x y w ∧ (w.1.1 = 2 →
      Inside (point d q η x w) ∧ Inside (point d r η y w) ∧
      triCost (point d q η x w) (point d r η y w) ≤ comparison d q r η x y w) := by
  filter_upwards [S.diag_mem,T.diag_mem,S.full_pos he,T.full_pos he,
    S.budget,T.budget,S.eqn,T.eqn,edge_log S he,edge_log T he,diag_log S he,diag_log T he]
    with w a b f g u v i j A B D E
  let L := log (full d q η x w) - log (full d r η y w)
  have h := row_lower (n := w.1.1) (p := fun k => occ d x (cut w k)) (q := fun k => occ d y (cut w k))
    a.1 b.1 (mul_pos he f) (mul_pos he g) (fun k hk => (A k hk).1) (fun k hk => (B k hk).1) u v
  have eq : (∑ k ∈ Finset.range w.1.1, gradCost (occ d x (cut w k)) (occ d y (cut w k))) =
      incident (charge d x y) w + (incident (occ d x) w - incident (occ d y) w)*(2*L) := by
    simp only [incident, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [gradCost,(A k hk).2,(B k hk).2,charge]
    unfold logDiff L
    ring
  have eq' : rowCost (diag d q η x w) (η * full d q η x w) (fun k => occ d x (cut w k))
      (diag d r η y w) (η * full d r η y w) (fun k => occ d y (cut w k)) w.1.1 =
      comparison d q r η x y w := by
    rw [rowCost,eq,gradCost,D,E,monoCost,log_mul he.ne' f.ne',log_mul he.ne' g.ne',comparison]
    unfold logDiff L
    rw [i,j]
    linear_combination 2*(log (full d q η x w) - log (full d r η y w))*(u-v)
  rw [eq'] at h
  exact h

end SparseLaw.Flow
