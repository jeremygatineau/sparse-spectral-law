module

public import SparseLaw.Slope.JointRow

@[expose] public section


/-! # Cancellation of the two diagonal charges before integration -/
open MeasureTheory Set Finset
open Real (log)
open scoped NNReal
noncomputable section
namespace SparseLaw.Slope.Joint
open Flow (gradCost split_grad sum_skip rest Inside triCost)
variable {d : ℝ≥0} {q : ℝ} {w : Star}
    (h : ValidRoot w) (hd : 0 < (d:ℝ)) (hq : 0 < q)

def changeIn (d : ℝ≥0) (s : Side) := log (total d Prod.fst s) - log (total d Prod.snd s)
def shift (d : ℝ≥0) (q : ℝ) (w : Star) :=
  2*log (field d q Prod.fst w) - 2*log (field d q Prod.snd w)
def diagonal (d : ℝ≥0) (q : ℝ) (w : Star) :=
  (diag d q Prod.fst w - diag d q Prod.snd w) * (changeIn d w.1 - changeIn d w.2)

include h hd hq

lemma dterm :
    gradCost (diag d q Prod.fst w) (diag d q Prod.snd w) = diagonal d q w +
      (diag d q Prod.fst w - diag d q Prod.snd w)*shift d q w := by
  obtain ⟨a,b⟩ := h.data hd hq
  obtain ⟨i,j,e⟩ := h.1.total_good hd
  obtain ⟨l,k,r⟩ := h.2.total_good hd
  dsimp only at e r
  by_cases u : total d Prod.fst w.1 = 0
  · simp [diagonal,diag,den,u,e.mp u,gradCost]
  by_cases v : total d Prod.fst w.2 = 0
  · simp [diagonal,diag,den,v,r.mp v,gradCost]
  rw [gradCost,a.diag_grad (lt_of_le_of_ne i (Ne.symm u)) (lt_of_le_of_ne l (Ne.symm v)),
    b.diag_grad (lt_of_le_of_ne j (Ne.symm (mt e.mpr u))) (lt_of_le_of_ne k (Ne.symm (mt r.mpr v)))]
  unfold diagonal shift changeIn
  ring

lemma eterm {i : ℕ} (hi : i ∈ range w.1.1) :
    gradCost (edge d q Prod.fst w i) (edge d q Prod.snd w i) =
      charge d q (cut w i) + (edge d q Prod.fst w i - edge d q Prod.snd w i)*shift d q w := by
  obtain ⟨a,b⟩ := h.data hd hq
  obtain ⟨j,k,e⟩ := h.1 i
  obtain ⟨l,m,r⟩ := h.2.total_good hd
  dsimp only at r
  have C : charge d q (cut w i) = (edge d q Prod.fst w i - edge d q Prod.snd w i) *
      (delta (w.1.2 i) - delta (step d q (cut w i).1)) := by
    have eq (x y : ℝ) : occ d x y = occ d y x := by unfold occ; rw [mul_comm x y]
    have j : contrast d (w.1.2 i) (step d q (cut w i).1) =
        edge d q Prod.fst w i - edge d q Prod.snd w i := by
      exact congrArg₂ (· - ·) (a.ratio hi) (b.ratio hi)
    have g (x y : Mark) : contrast d x y = contrast d y x :=
      congrArg₂ (· - ·) (eq _ _) (eq _ _)
    change contrast d (w.1.2 i) (step d q (cut w i).1) * delta (w.1.2 i) -
      contrast d (step d q (cut w i).1) (w.1.2 i) * delta (step d q (cut w i).1) = _
    rw [g (step d q (cut w i).1),j,mul_sub]
  rw [C]
  by_cases u : (w.1.2 i).1 = 0
  · simp [edge,u,e.mp u,gradCost]
  by_cases v : total d Prod.fst w.2 = 0
  · simp [edge,v,r.mp v,gradCost]
  rw [gradCost,a.edge_grad hi (lt_of_le_of_ne j (Ne.symm u)) (lt_of_le_of_ne l (Ne.symm v)),
    b.edge_grad hi (lt_of_le_of_ne k (Ne.symm (mt e.mpr u))) (lt_of_le_of_ne m (Ne.symm (mt r.mpr v)))]
  simp only [delta,step,shift]
  ring

lemma row_eq : row d q w = diagonal d q w + incident (charge d q) w := by
  obtain ⟨a,b⟩ := h.data hd hq
  unfold row incident
  rw [dterm h hd hq,sum_congr rfl (fun _ hi => eterm h hd hq hi),sum_add_distrib,
    ← sum_mul,sum_sub_distrib]
  have e : (∑ i ∈ range w.1.1, edge d q Prod.fst w i) = 1-diag d q Prod.fst w := by
    linarith only [a.budget]
  have u : (∑ i ∈ range w.1.1, edge d q Prod.snd w i) = 1-diag d q Prod.snd w := by
    linarith only [b.budget]
  rw [e,u]
  ring

lemma cancel : row d q w + row d q w.swap =
    incident (charge d q) w + incident (charge d q) w.swap := by
  have h' : ValidRoot w.swap := ⟨h.2,h.1⟩
  rw [row_eq h hd hq,row_eq h' hd hq]
  have e : diagonal d q w.swap = -diagonal d q w := by
    simp only [diagonal,diag,den,Prod.fst_swap,Prod.snd_swap,mul_comm (total d _ w.2)]
    ring
  rw [e]
  ring

end SparseLaw.Slope.Joint
