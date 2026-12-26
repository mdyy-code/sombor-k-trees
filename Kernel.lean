module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A finite analytic inequality for the Sombor coindex.
It covers the sharp kernel and summation argument, not the graph reduction.
-/
namespace Sombor
open Finset

noncomputable def gap (x y : ℝ) : ℝ :=
  Real.sqrt 2 * (x+y) - Real.sqrt (x^2+y^2)

/-- The norm inequality behind the sharp constant. -/
theorem kernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2*Real.sqrt 2*x*y ≤ (x+y)*gap x y := by
  let r := Real.sqrt (x^2+y^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hl : x+y ≤ Real.sqrt 2*r := by
    by_contra! h
    have h' := mul_self_lt_mul_self (show 0 ≤ Real.sqrt 2*r by positivity) h
    rw [← sq, mul_pow, h2, hr2] at h'
    nlinarith [sq_nonneg (x-y)]
  have hp := mul_le_mul_of_nonneg_right hl hr
  rw [mul_assoc, ← sq, hr2] at hp
  unfold gap
  change 2 * Real.sqrt 2 * x * y ≤ (x+y) * (Real.sqrt 2*(x+y) - r)
  linarith

/-- Tangent bound with denominators cleared. -/
theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (A m : ℝ) :
    4*Real.sqrt 2*A*m*(x*y) - Real.sqrt 2*m^2*(x^2*y+x*y^2)
       ≤ 2*A^2 * gap x y := by
  apply le_of_mul_le_mul_left _ (add_pos hx hy)
  have hk := mul_le_mul_of_nonneg_left (kernel hx hy) (sq_nonneg A)
  have hq := mul_nonneg (show 0 ≤ Real.sqrt 2*x*y by positivity)
    (sq_nonneg (2*A-m*(x+y)))
  linarith

/-- Sharp finite inequality, valid for every positive finite list. -/
theorem sharp {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (ne : s.Nonempty) :
    Real.sqrt 2 * (∑ i ∈ s, x i)^3 ≤
    (∑ i ∈ s, x i^2) * (∑ i ∈ s, ∑ j ∈ s, gap (x i) (x j)) := by
  let m := ∑ i ∈ s, x i
  let A := ∑ i ∈ s, x i ^ 2
  have pos : 0 < A := sum_pos (fun i hi => pow_pos (hx i hi) 2) ne
  have h := sum_le_sum (s := s) fun i hi =>
    sum_le_sum (s := s) fun j hj => tangent (hx i hi) (hx j hj) A m
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at h
  apply le_of_mul_le_mul_left _ pos
  dsimp [A,m] at h ⊢
  linarith

#print axioms kernel
#print axioms tangent
#print axioms sharp


/-- The lower estimate from the counterexample beats the degree-four upper
estimate for the path square, for every real t at least 20. -/
theorem strict_gap (t : ℝ) (ht : 20 ≤ t) :
    2*Real.sqrt 2*(t^2+2*t)^2 <
      Real.sqrt 2*t^2*(t^2-1)+(2*t-2)*t^2*(t+2) := by
  let r := Real.sqrt 2
  have hs : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : r ≤ 10/7 := by nlinarith
  have ha : 0 ≤ (2-r)*(t-20)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hb : 0 ≤ (82-48*r)*(t-20) :=
    mul_nonneg (by linarith) (by linarith)
  have hc : 0 < (2-r)*(t-20)^2 + (82-48*r)*(t-20) + 836-569*r := by
    linarith
  have h := mul_pos (pow_pos (by linarith : 0 < t) 2) hc
  dsimp [r] at h
  linarith
#print axioms strict_gap


/-- The exact difference of the two nonedge sums in the one-vertex
modification, using the pair counts in the article. -/
theorem one_vertex (n : ℝ) (hn : 19 ≤ n) :
    (19:ℝ)/100 < (n-9)*(Real.sqrt 20+Real.sqrt 41-Real.sqrt 32-5) +
      2*Real.sqrt 29 + 2*Real.sqrt 8 + Real.sqrt 34 - Real.sqrt 18 - 20 := by
  have h20 : 4472/1000 < Real.sqrt 20 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 20 by norm_num), Real.sqrt_nonneg (20:ℝ)]
  have h41 : 6403/1000 < Real.sqrt 41 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 41 by norm_num), Real.sqrt_nonneg (41:ℝ)]
  have h32 : Real.sqrt 32 < 5657/1000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 32 by norm_num), Real.sqrt_nonneg (32:ℝ)]
  have h29 : 5385/1000 < Real.sqrt 29 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num), Real.sqrt_nonneg (29:ℝ)]
  have h8 : 2828/1000 < Real.sqrt 8 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg (8:ℝ)]
  have h34 : 5830/1000 < Real.sqrt 34 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 34 by norm_num), Real.sqrt_nonneg (34:ℝ)]
  have h18 : Real.sqrt 18 < 4243/1000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 18 by norm_num), Real.sqrt_nonneg (18:ℝ)]
  have hc : 0 < Real.sqrt 20+Real.sqrt 41-Real.sqrt 32-5 := by linarith
  linarith [mul_nonneg (show 0 ≤ n-19 by linarith) hc.le]
#print axioms one_vertex

/-- The explicit order-18 witness, after counting nonedges by degree. -/
theorem first_gap : (246:ℝ)/1000 <
    23*Real.sqrt 41 + 15*Real.sqrt 29 + 8*Real.sqrt 34 + 5*Real.sqrt 8
    + 4*Real.sqrt 13 + 1*Real.sqrt 20 + 1*Real.sqrt 50 - 45*Real.sqrt 32 - 60 := by
  have h41 : 6403124/1000000 < Real.sqrt 41 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 41 by norm_num), Real.sqrt_nonneg (41:ℝ)]
  have h29 : 5385164/1000000 < Real.sqrt 29 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num), Real.sqrt_nonneg (29:ℝ)]
  have h34 : 5830951/1000000 < Real.sqrt 34 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 34 by norm_num), Real.sqrt_nonneg (34:ℝ)]
  have h8 : 2828427/1000000 < Real.sqrt 8 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg (8:ℝ)]
  have h13 : 3605551/1000000 < Real.sqrt 13 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num), Real.sqrt_nonneg (13:ℝ)]
  have h20 : 4472135/1000000 < Real.sqrt 20 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 20 by norm_num), Real.sqrt_nonneg (20:ℝ)]
  have h50 : 7071067/1000000 < Real.sqrt 50 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 50 by norm_num), Real.sqrt_nonneg (50:ℝ)]
  have h32 : Real.sqrt 32 < 56568543/10000000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 32 by norm_num), Real.sqrt_nonneg (32:ℝ)]
  linarith
#print axioms first_gap

end Sombor

/-! Explicit two-trees. Vertices have names 1,...,n. An unordered pair
is represented in increasing order. Start at edge (1,2), then each
entry attaches the next fresh vertex to both ends of a present edge. -/

namespace Sombor
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

abbrev Edge := ℕ × ℕ

def edgesOf (i : ℕ) (edges : List Edge) : List Edge → List Edge
  | [] => edges
  | (a,b) :: rest => edgesOf (i+1) ((a,i) :: (b,i) :: edges) rest

def legal (i : ℕ) (edges : List Edge) : List Edge → Bool
  | [] => true
  | (a,b) :: rest =>
    decide (1 ≤ a ∧ a < b ∧ b < i) && edges.contains (a,b) &&
    legal (i+1) ((a,i) :: (b,i) :: edges) rest

def twoTree (n : ℕ) (edges : List Edge) : Prop :=
  3 ≤ n ∧ ∃ history : List Edge, history.length + 2 = n ∧
    legal 3 [(1,2)] history = true ∧ edgesOf 3 [(1,2)] history = edges

def pairs (n : ℕ) : List Edge :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i+1,j+1)

def squarePath (n : ℕ) : List Edge :=
  (pairs n).filter fun e => e.2 - e.1 ≤ 2

def degreesAt (edges : List Edge) (v : ℕ) : ℕ :=
  (edges.filter fun e => e.1 == v || e.2 == v).length

def squares (n : ℕ) (edges : List Edge) : List ℕ :=
  ((pairs n).filter fun e => !(edges.contains e)).map fun e =>
    (degreesAt edges e.1)^2 + (degreesAt edges e.2)^2

noncomputable def weight (s : ℕ) : ℝ := Real.sqrt s

noncomputable def coindex (n : ℕ) (edges : List Edge) : ℝ :=
  ((squares n edges).map weight).sum

def w18 : List Edge :=
  [(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),
   (7,9),(9,10),(10,11),(11,12),(8,9),(8,14),(14,15),(14,16),(15,16)]

def graph18 := edgesOf 3 [(1,2)] w18

theorem legal18 : twoTree 18 graph18 := by
  refine ⟨by decide, w18, by decide, ?_, rfl⟩
  decide +kernel

def expand (counts : List (ℕ × ℕ)) : List ℕ :=
  counts.flatMap fun e => List.replicate e.2 e.1

def tableW : List (ℕ × ℕ) :=
  [(8,6),(13,6),(18,1),(20,27),(25,12),(29,15),(32,21),(34,8),(41,23),(50,1)]

def tableP : List (ℕ × ℕ) :=
  [(8,1),(13,2),(18,1),(20,26),(25,24),(32,66)]

def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: t => if x ≤ a then x :: a :: t else a :: put x t

def arrange : List ℕ → List ℕ
  | [] => []
  | x :: t => put x (arrange t)

theorem put_perm (x : ℕ) (l : List ℕ) : (put x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a t ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons a ih).trans (List.Perm.swap x a t)

theorem arrange_perm (l : List ℕ) : (arrange l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a t ih => exact (put_perm _ _).trans (List.Perm.cons a ih)

theorem countW : arrange (squares 18 graph18) = expand tableW := by
  decide +kernel
theorem countP : arrange (squares 18 (squarePath 18)) = expand tableP := by
  decide +kernel

noncomputable def total (xs : List (ℕ × ℕ)) : ℝ :=
  (xs.map fun e => (e.2 : ℝ) * weight e.1).sum

theorem expand_sum (xs : List (ℕ × ℕ)) :
    ((expand xs).map weight).sum = total xs := by
  induction xs with
  | nil => simp [expand, total]
  | cons a l ih =>
    simp [expand, total, List.sum_replicate, nsmul_eq_mul] at ih ⊢
    exact ih

theorem eval_counts (n : ℕ) (edges : List Edge) (t : List (ℕ × ℕ))
    (h : arrange (squares n edges) = expand t) :
    coindex n edges = total t := by
  have hperm : (arrange (squares n edges)).Perm (squares n edges) :=
    arrange_perm _
  rw [h] at hperm
  exact (hperm.map weight).sum_eq.symm.trans (expand_sum t)

theorem counterexample18 : ∃ edges, twoTree 18 edges ∧
    coindex 18 (squarePath 18) + (246:ℝ)/1000 < coindex 18 edges := by
  refine ⟨graph18, legal18, ?_⟩
  rw [eval_counts _ _ _ countP, eval_counts _ _ _ countW]
  norm_num [total, tableP, tableW, weight]
  have h25 : Real.sqrt 25 = 5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 25 by norm_num), Real.sqrt_nonneg (25:ℝ)]
  linarith [first_gap]

#print axioms counterexample18
end Sombor
