/-
  QMaxDCutCert/SpechtBlocks.lean
  Exact integer-scaled Gram-SOS certificates for chord-safe SU(d)-invariant density matrices
  in the Specht irrep S^{(2, 1^{d-1})} = sgn (x) std(S_{d+1}).
  Pure Init Lean 4.36.0 (0 sorry, 0 external imports).
-/
namespace QMaxDCutCert

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hprod : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := by grind
    omega

def matGet (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

def vecGet (v : List Int) (i : Nat) : Int :=
  v.getD i 0

def gramEntry : List Int -> List (List Int) -> Nat -> Nat -> Int
  | w :: ws', u :: us', i, j => w * vecGet u i * vecGet u j + gramEntry ws' us' i j
  | _, _, _, _ => 0

def dotInt (n : Nat) (u x : List Int) : Int :=
  (List.range n).foldl (fun acc i => acc + vecGet u i * vecGet x i) 0

def sosForm (n : Nat) : List Int -> List (List Int) -> List Int -> Int
  | w :: ws', u :: us', x => let d := dotInt n u x; w * (d * d) + sosForm n ws' us' x
  | _, _, _ => 0

theorem sosForm_nonneg (n : Nat) (ws : List Int) (us : List (List Int)) (x : List Int)
    (hw : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ sosForm n ws us x := by
  induction ws generalizing us with
  | nil => simp [sosForm]
  | cons w ws' ih =>
    cases us with
    | nil => simp [sosForm]
    | cons u us' =>
      simp only [sosForm]
      have hw0 : 0 ≤ w := hw w (List.mem_cons_self ..)
      have hws : ∀ w' ∈ ws', 0 ≤ w' := fun w' hm => hw w' (List.mem_cons_of_mem w hm)
      have hterm : 0 ≤ w * (dotInt n u x * dotInt n u x) :=
        Int.mul_nonneg hw0 (sq_nonneg _)
      exact Int.add_nonneg hterm (ih us' hws)

/-- Edge energy numerator for 2*L*<h_uv> = 2*L - (M_uu + M_vv - 2*M_uv) where M = L*R. -/
def edgeNum2L (L : Int) (M : List (List Int)) (u v : Nat) : Int :=
  2 * L - (matGet M u u + matGet M v v - 2 * matGet M u v)

-- 1. R_C4 in SU(3): L = 4, 4*R_C4 = v1 v1^T + v2 v2^T
def M_C4 : List (List Int) :=
  [[1, 0, -1, 0], [0, 1, 0, -1], [-1, 0, 1, 0], [0, -1, 0, 1]]
def W_C4 : List Int := [1, 1]
def U_C4 : List (List Int) := [[1, 0, -1, 0], [0, 1, 0, -1]]

theorem R_C4_gram_exact :
    ∀ i < 4, ∀ j < 4, matGet M_C4 i j = gramEntry W_C4 U_C4 i j := by decide
theorem R_C4_weights_pos : ∀ w ∈ W_C4, 0 ≤ w := by decide
theorem R_C4_row_sums_zero :
    ∀ i < 4, (List.range 4).foldl (fun acc j => acc + matGet M_C4 i j) 0 = 0 := by decide
theorem R_C4_trace_eq :
    (List.range 4).foldl (fun acc i => acc + matGet M_C4 i i) 0 = 4 := by decide
theorem R_C4_edges_and_chords :
    edgeNum2L 4 M_C4 0 1 = 6 ∧ edgeNum2L 4 M_C4 1 2 = 6 ∧
    edgeNum2L 4 M_C4 2 3 = 6 ∧ edgeNum2L 4 M_C4 0 3 = 6 ∧
    edgeNum2L 4 M_C4 0 2 = 4 ∧ edgeNum2L 4 M_C4 1 3 = 4 ∧
    (3 * edgeNum2L 4 M_C4 0 2 ≥ 2 * 4) ∧ (3 * edgeNum2L 4 M_C4 1 3 ≥ 2 * 4) := by decide

-- 2. R_P4 in SU(3): L = 148, 148*R_P4 = v v^T with v = (7, 5, -5, -7)
def U_P4 : List (List Int) := [[7, 5, -5, -7]]
def W_P4 : List Int := [1]
def M_P4 : List (List Int) :=
  [[49, 35, -35, -49], [35, 25, -25, -35], [-35, -25, 25, 35], [-49, -35, 35, 49]]

theorem R_P4_gram_exact :
    ∀ i < 4, ∀ j < 4, matGet M_P4 i j = gramEntry W_P4 U_P4 i j := by decide
theorem R_P4_weights_pos : ∀ w ∈ W_P4, 0 ≤ w := by decide
theorem R_P4_row_sums_zero :
    ∀ i < 4, (List.range 4).foldl (fun acc j => acc + matGet M_P4 i j) 0 = 0 := by decide
theorem R_P4_trace_eq :
    (List.range 4).foldl (fun acc i => acc + matGet M_P4 i i) 0 = 148 := by decide
theorem R_P4_edges_and_chords :
    edgeNum2L 148 M_P4 0 1 + edgeNum2L 148 M_P4 1 2 + edgeNum2L 148 M_P4 2 3 = 780 ∧
    3 * edgeNum2L 148 M_P4 0 2 ≥ 2 * 148 ∧
    3 * edgeNum2L 148 M_P4 1 3 ≥ 2 * 148 ∧
    3 * edgeNum2L 148 M_P4 0 3 ≥ 2 * 148 := by decide

-- 3. R_C5^(4) in SU(4): L = 819000, exact rank-4 rational LDL^T Gram-SOS
def L_C5 : Int := 819000
def M_C5 : List (List Int) := [
  [163800, 49140, -131040, -131040, 49140],
  [49140, 163800, 49140, -131040, -131040],
  [-131040, 49140, 163800, 49140, -131040],
  [-131040, -131040, 49140, 163800, 49140],
  [49140, -131040, -131040, 49140, 163800]
]
def W_C5 : List Int := [1638, 18, 5, 2275]
def U_C5 : List (List Int) := [
  [10, 3, -8, -8, 3],
  [0, 91, 54, -56, -89],
  [0, 0, 36, -7, -29],
  [0, 0, 0, 1, -1]
]

theorem R_C5_gram_exact :
    ∀ i < 5, ∀ j < 5, matGet M_C5 i j = gramEntry W_C5 U_C5 i j := by decide
theorem R_C5_weights_pos : ∀ w ∈ W_C5, 0 ≤ w := by decide
theorem R_C5_row_sums_zero :
    ∀ i < 5, (List.range 5).foldl (fun acc j => acc + matGet M_C5 i j) 0 = 0 := by decide
theorem R_C5_trace_eq :
    (List.range 5).foldl (fun acc i => acc + matGet M_C5 i i) 0 = L_C5 := by decide
theorem R_C5_edges_and_chords :
    50 * edgeNum2L L_C5 M_C5 0 1 = 2 * 43 * L_C5 ∧
    50 * edgeNum2L L_C5 M_C5 1 2 = 2 * 43 * L_C5 ∧
    50 * edgeNum2L L_C5 M_C5 2 3 = 2 * 43 * L_C5 ∧
    50 * edgeNum2L L_C5 M_C5 3 4 = 2 * 43 * L_C5 ∧
    50 * edgeNum2L L_C5 M_C5 0 4 = 2 * 43 * L_C5 ∧
    25 * edgeNum2L L_C5 M_C5 0 2 = 2 * 16 * L_C5 ∧
    25 * edgeNum2L L_C5 M_C5 0 3 = 2 * 16 * L_C5 ∧
    25 * edgeNum2L L_C5 M_C5 1 3 = 2 * 16 * L_C5 ∧
    25 * edgeNum2L L_C5 M_C5 1 4 = 2 * 16 * L_C5 ∧
    25 * edgeNum2L L_C5 M_C5 2 4 = 2 * 16 * L_C5 ∧
    8 * (2 * 16) ≥ 3 * (2 * 25) := by decide

end QMaxDCutCert
