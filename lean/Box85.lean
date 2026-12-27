import Init

/-! A two-dimensional counterexample to the universal single-sphere description.
    The statement quantifies over every dimension and every side length.
    The proof of the counterexample uses only arithmetic on the original metric. -/

namespace Box85

inductive Color where
  | red | blue | green
  deriving DecidableEq

open Color

variable {r : Nat} {L : Fin r → Nat}

abbrev Box (L : Fin r → Nat) := (i : Fin r) → Fin (L i + 1)

def delta (u v : Nat) : Nat := (u - v) + (v - u)

def distance (x y : Box L) : Nat :=
  (List.ofFn fun i ↦ delta (x i).val (y i).val).sum

def diameter (L : Fin r → Nat) := (List.ofFn L).sum

def Exact (c : Box L → Color) : Prop := ∀ t, ∃ x, c x = t

def Free (c : Box L → Color) : Prop :=
  ∀ x y z, c x ≠ c y → c y ≠ c z → c x ≠ c z → distance x y ≠ distance y z

def Opposite (p q : Box L) : Prop :=
  ∀ i, ((p i).val = 0 ∧ (q i).val = L i) ∨ ((p i).val = L i ∧ (q i).val = 0)

def Parameters (L : Fin r → Nat) (a b : Nat) : Prop :=
  0 < diameter L - a - b ∧ (diameter L - a - b) % 2 = 1 ∧
  ∀ i, max (2 * a + b) (a + 2 * b) < L i

/-- R, B, G are three distinct labels, so this quantifies over all global permutations. -/
def Representable (c : Box L → Color) : Prop :=
  ∃ R B G : Color, R ≠ B ∧ B ≠ G ∧ R ≠ G ∧
    ∃ p q : Box L, Opposite p q ∧ ∃ a b : Nat, Parameters L a b ∧
      (∀ x, c x = B ↔ distance p x = a) ∧
      (∀ x, c x = G ↔ distance q x = b) ∧
      (∀ x, c x = R ↔ distance p x ≠ a ∧ distance q x ≠ b)

def Claim : Prop :=
  ∀ (n : Nat), 2 ≤ n → ∀ (s : Fin n → Nat), (∀ i, 3 ≤ s i) →
  ∀ c : Box s → Color, Exact c → (Free c ↔ Representable c)

def sides : Fin 2 → Nat := Fin.cases 5 (fun _ ↦ 6)

abbrev X := Box sides

def pt (i : Fin 6) (j : Fin 7) : X :=
  Fin.cases (motive := fun k ↦ Fin (sides k + 1)) i (fun _ ↦ j)

def level (x : X) := (x 0).val + (x 1).val

def ink (x : X) : Color :=
  if level x = 11 then green else if level x = 0 ∨ level x = 2 then blue else red

theorem legal : ∀ i, 3 ≤ sides i := by decide

theorem onto : Exact ink := by
  intro t
  cases t with
  | red => exact ⟨pt 1 0, rfl⟩
  | blue => exact ⟨pt 0 0, rfl⟩
  | green => exact ⟨pt 5 6, rfl⟩

theorem metric (x y : X) :
    distance x y = delta (x 0).val (y 0).val + delta (x 1).val (y 1).val := by
  simp only [distance, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  rfl

theorem sym (x y : X) : distance x y = distance y x := by
  rw [metric, metric]
  unfold delta
  omega

theorem bounds (x : X) : (x 0).val ≤ 5 ∧ (x 1).val ≤ 6 :=
  ⟨Nat.le_of_lt_succ (x 0).isLt, Nat.le_of_lt_succ (x 1).isLt⟩

theorem greenLevel (x : X) (h : ink x = green) : level x = 11 := by
  unfold ink at h
  split at h
  · assumption
  · split at h <;> contradiction

theorem blueLevel (x : X) (h : ink x = blue) : level x = 0 ∨ level x = 2 := by
  unfold ink at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

theorem redLevel (x : X) (h : ink x = red) :
    level x ≠ 0 ∧ level x ≠ 2 ∧ level x ≠ 11 := by
  unfold ink at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · omega

theorem fromGreen (g x : X) (hg : ink g = green) :
    distance g x + level x = 11 := by
  have ht := greenLevel g hg
  have bg := bounds g
  have bx := bounds x
  rw [metric]
  unfold level at ht ⊢
  unfold delta
  omega

/-- Check all three centers without assuming that the triple lies on a geodesic. -/
theorem threeCenters (b g u : X) (hb : ink b = blue) (hg : ink g = green)
    (hu : ink u = red) :
    distance b g ≠ distance b u ∧ distance g b ≠ distance g u ∧
      distance u b ≠ distance u g := by
  have h := blueLevel b hb
  have k := redLevel u hu
  have t := fromGreen g b hg
  have s := fromGreen g u hg
  rw [sym b g, sym u g, sym u b]
  have bu := bounds u
  have bb := bounds b
  rw [metric b u]
  unfold level at h k t s
  unfold delta
  constructor
  · omega
  constructor
  · omega
  · omega

theorem noRainbow : Free ink := by
  intro x y z hxy hyz hxz e
  rw [sym x y] at e
  have e' := e.symm
  cases hx : ink x <;> cases hy : ink y <;> cases hz : ink z <;>
    simp only [hx, hy, hz, ne_eq, not_true_eq_false] at hxy hyz hxz
  all_goals try contradiction
  all_goals
    first
    | exact (threeCenters _ _ _ hy hx hz).1 e
    | exact (threeCenters _ _ _ hy hz hx).1 e'
    | exact (threeCenters _ _ _ hx hy hz).2.1 e
    | exact (threeCenters _ _ _ hz hy hx).2.1 e'
    | exact (threeCenters _ _ _ hx hz hy).2.2 e
    | exact (threeCenters _ _ _ hz hx hy).2.2 e'

/-- Even containment in a single corner sphere is impossible for both red and blue. -/
theorem onlyGreen (p : X) (hp : (p 0).val = 0 ∨ (p 0).val = 5) (t : Color) (a : Nat)
    (h : ∀ x, ink x = t → distance p x = a) : t = green := by
  cases t with
  | red =>
    have e := (h (pt 3 0) rfl).trans (h (pt 4 0) rfl).symm
    rw [metric, metric] at e
    change delta (p 0).val 3 + delta (p 1).val 0 =
      delta (p 0).val 4 + delta (p 1).val 0 at e
    unfold delta at e
    omega
  | blue =>
    have e := (h (pt 0 0) rfl).trans (h (pt 2 0) rfl).symm
    rw [metric, metric] at e
    change delta (p 0).val 0 + delta (p 1).val 0 =
      delta (p 0).val 2 + delta (p 1).val 0 at e
    unfold delta at e
    omega
  | green => rfl

theorem noRepresentation : ¬ Representable ink := by
  rintro ⟨R, B, G, _, hBG, _, p, q, hpq, a, b, _, hb, hg, _⟩
  have h := hpq 0
  change ((p 0).val = 0 ∧ (q 0).val = 5) ∨ ((p 0).val = 5 ∧ (q 0).val = 0) at h
  have ep := onlyGreen p (by omega) B a (fun x ↦ (hb x).mp)
  have eq := onlyGreen q (by omega) G b (fun x ↦ (hg x).mp)
  exact hBG (ep.trans eq.symm)

theorem witness : Exact ink ∧ Free ink ∧ ¬ Representable ink :=
  ⟨onto, noRainbow, noRepresentation⟩

theorem refutation : ¬ Claim := by
  intro universal
  exact noRepresentation ((universal 2 (by decide) sides legal ink onto).mp noRainbow)

end Box85
