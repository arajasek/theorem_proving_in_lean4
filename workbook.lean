open Classical

variable (p q r : Prop)

-- commutativity of ∧ and ∨
example : p ∧ q ↔ q ∧ p := Iff.intro (fun h: p ∧ q => And.intro h.right h.left) (fun h: q ∧ p => And.intro h.right h.left)
example : p ∨ q ↔ q ∨ p := ⟨fun h => Or.elim h (fun hp => Or.intro_right q hp) (fun hq => Or.intro_left p hq), fun h => Or.elim h (fun hq => Or.intro_right p hq) (fun hp => Or.intro_left q hp)⟩ 

-- associativity of ∧ and ∨
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) := ⟨fun h => ⟨h.left.left, ⟨h.left.right, h.right⟩  ⟩, fun h => ⟨⟨h.left, h.right.left⟩, h.right.right⟩⟩ 
example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) := Iff.intro (fun h => Or.elim h (fun hpq => Or.elim hpq (fun hp => Or.intro_left (q ∨ r) hp) (fun hq => Or.intro_right p (Or.intro_left r hq))) (fun hr => Or.intro_right p (Or.intro_right q hr))) 
  (fun hpqr => Or.elim hpqr (fun hp => Or.intro_left r (Or.intro_left q hp)) (fun hqr => Or.elim hqr (fun hq => Or.intro_left r (Or.intro_right p hq)) (fun hr => Or.intro_right (p ∨ q) hr)))

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  ⟨fun h => Or.elim h.2 (fun hq => Or.intro_left (p ∧ r) ⟨h.1, hq⟩) (fun hr => Or.intro_right (p ∧ q) (⟨h.1, hr⟩)), fun h => Or.elim h (fun h => ⟨h.1, (Or.intro_left r h.2)⟩) (fun h => ⟨h.1, (Or.intro_right q h.2)⟩)⟩  
  example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := ⟨fun h => Or.elim h (fun hp => ⟨Or.intro_left q hp, Or.intro_left r hp⟩) (fun hqr => ⟨Or.intro_right p hqr.1, Or.intro_right p hqr.2⟩), 
    fun h => Or.elim h.1 (fun hp => Or.intro_left (q ∧ r) hp) (fun hq => Or.elim h.2 (fun hp => Or.intro_left (q ∧ r) hp) (fun hr => Or.intro_right p ⟨hq, hr⟩))⟩ 

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) := ⟨fun h => fun hpq => h hpq.1 hpq.2, fun h => fun hp => fun hq => h ⟨hp, hq⟩⟩    
example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := ⟨fun h => ⟨fun hp => h (Or.intro_left q hp), fun hq => h (Or.intro_right p hq)⟩, fun h => fun hpOrq => Or.elim hpOrq (fun hp => h.1 hp) (fun hq => h.2 hq)⟩  
example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := ⟨fun h => ⟨fun hp => h (Or.intro_left q hp), fun hq => h (Or.intro_right p hq)⟩, fun h => fun hpOrq => Or.elim hpOrq (fun hp => h.1 hp) (fun hq => h.2 hq)⟩  
example : ¬p ∨ ¬q → ¬(p ∧ q) := fun h => fun hpAndq => Or.elim h (fun hp => hp hpAndq.1) (fun hq => hq hpAndq.2)
example : ¬(p ∧ ¬p) := fun h => h.2 h.1
example : p ∧ ¬q → ¬(p → q) := fun h => fun hpImpq => h.2 (hpImpq h.1)
example : ¬p → (p → q) := fun h => fun hp => False.elim (h hp)
example : (¬p ∨ q) → (p → q) := fun h => Or.elim h (fun hpF => fun hp => False.elim (hpF hp)) (fun hq => fun _ => hq)
example : p ∨ False ↔ p := ⟨fun hpOrFalse => Or.elim hpOrFalse (fun hp => hp) (fun hFalse => False.elim hFalse), fun hp => Or.intro_left False hp⟩ 
example : p ∧ False ↔ False := ⟨fun hpAndFalse => hpAndFalse.2, fun hFalse => False.elim hFalse⟩ 
example : (p → q) → (¬q → ¬p) := fun hpImpq => fun hqF => fun hp => hqF (hpImpq hp)

variable (p q r : Prop)

example : (p → q ∨ r) → ((p → q) ∨ (p → r)) := fun hpqr => byCases 
  (fun hp: p => Or.elim (hpqr hp) (fun hq: q => Or.intro_left (p -> r) (fun hp': p => hq)) (fun hr: r => Or.intro_right (p -> q) (fun hp': p => hr))) 
  (fun hnp: ¬p => Or.intro_left (p -> r) (fun hp: p => False.elim (hnp hp)))

example : ¬(p ∧ q) → ¬p ∨ ¬q := fun hnpaq => byCases 
  (fun hp: p => byCases
    (fun hq: q => False.elim (hnpaq (And.intro hp hq)))
    (fun hnq: ¬q => Or.intro_right (p -> False) hnq))
  (fun hnp: ¬ p => Or.intro_left (q -> False) hnp)

example : ¬(p → q) → p ∧ ¬q := fun hnpq => byCases 
  (fun hp: p => byCases
    (fun hq: q => False.elim (hnpq (fun _ => hq)))
    (fun hnq: ¬q => And.intro hp hnq))
  (fun hnp : ¬p => False.elim (hnpq (fun h1 : p => False.elim (hnp h1))))
    
example : p ∨ ¬p := em p
example : (((p → q) → p) → p) := byCases 
  (fun hp: p => fun _ => hp)
  (fun hnp: ¬p => fun h => h fun hp => False.elim (hnp hp))

variable (α : Type) (p q : α → Prop)

example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) := 
  ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩, fun h => fun x => ⟨h.1 x, h.2 x⟩⟩ 
example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) := fun hpImpq => fun hp => fun x => (hpImpq x) (hp x)
example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x := fun h => fun x => Or.elim h (fun hp => Or.intro_left (q x) (hp x)) (fun hq => Or.intro_right (p x) (hq x))

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : α → ((∀ x : α, r) ↔ r) := fun x => ⟨fun h => h x, fun hr => fun _ => hr⟩ 
example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r := ⟨fun h => byCases
  (fun hr : r => Or.intro_right (∀ x, p x) hr)
  (fun hnr : ¬r => Or.intro_left r (fun x => Or.elim (h x) (fun hpx => hpx) (fun hr => False.elim (hnr hr)))),
  fun h => fun x => Or.elim h (fun hpx => Or.intro_left r (hpx x)) (fun hr => Or.intro_right (p x) hr)⟩ 
example : (∀ x, r → p x) ↔ (r → ∀ x, p x) := ⟨fun h => fun hr => fun x => h x hr, fun h => fun x => fun hr => h hr x⟩ 

variable (men : Type) (barber : men)
variable (shaves : men → men → Prop)

example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False := byCases
  (fun hYes : (shaves barber barber) => (h barber).1 hYes hYes)
  (fun hNo : ¬(shaves barber barber) => hNo ((h barber).2 hNo))

def even (n : Nat) : Prop := sorry

def prime (n : Nat) : Prop := sorry

def infinitely_many_primes : Prop := sorry

def Fermat_prime (n : Nat) : Prop := sorry

def infinitely_many_Fermat_primes : Prop := sorry

def goldbach_conjecture : Prop := sorry

def Goldbach's_weak_conjecture : Prop := sorry

def Fermat's_last_theorem : Prop := sorry

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : (∃ x : α, r) → r := fun h => Exists.elim h (fun x => fun r => r)
example (a : α) : r → (∃ x : α, r) := fun hr => ⟨a, hr⟩
example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := ⟨fun ⟨x, hpx, hr⟩ => ⟨⟨x, hpx⟩, hr⟩, fun ⟨⟨x, hpx⟩, hr⟩ => ⟨x, hpx, hr⟩⟩    
example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := ⟨fun ⟨x, hpqx⟩ => Or.elim hpqx (fun hp => Or.intro_left (∃ x, q x) ⟨x, hp⟩) (fun hq => Or.intro_right (∃ x, p x) ⟨x, hq⟩),
  fun h => Or.elim h (fun ⟨x, hp⟩ => ⟨x, Or.intro_left (q x) hp⟩) (fun ⟨x, hq⟩ => ⟨x, Or.intro_right (p x) hq⟩)⟩  

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := ⟨fun h => fun ⟨x, hnpx⟩ => False.elim (hnpx (h x)), fun h => fun x => byCases
  (fun hp: p x => hp)
  (fun hnp: ¬p x => False.elim (h ⟨x, hnp⟩))⟩

example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := ⟨fun ⟨x, hpx⟩ => fun contra => False.elim (contra x hpx), fun h => byContradiction
  (fun contra: ¬ ∃ x, p x => 
    have h1: ∀ x, ¬ p x := fun x => fun hpx => False.elim (contra ⟨x, hpx⟩)
    False.elim (h h1))⟩

example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := ⟨fun h => fun x => fun hpx => False.elim (h ⟨x, hpx⟩), 
  fun h => fun ⟨x, hpx⟩ => False.elim (h x hpx)⟩ 

example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := ⟨fun h => byContradiction
  (fun contra: ¬∃ x, ¬ p x => 
    have h1: ∀ x, p x := fun x => byContradiction (fun c2: ¬ p x => False.elim (contra ⟨x, c2⟩))
    False.elim (h h1)), fun ⟨x, hnpx⟩ => fun contra => hnpx (contra x)⟩ 

example : (∀ x, p x → r) ↔ (∃ x, p x) → r := ⟨fun h => fun ⟨x, hpx⟩ => (h x) hpx, fun h1 => fun x => fun hpx => h1 ⟨x, hpx⟩⟩ 
example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := ⟨fun ⟨x, hpxr⟩ => fun h => hpxr (h x), fun h => byCases
  (fun h1 : (∃ x, ¬ p x) => match h1 with 
  | ⟨x, hnpx⟩ => ⟨x, fun hpx => False.elim (hnpx hpx)⟩)
  (fun h1 : ¬(∃ x, ¬ p x) => 
    have h2 : (∀ x, p x) := fun x => byContradiction
      fun hnp: ¬ p x => False.elim (h1 ⟨x, hnp⟩)
    ⟨a, fun _ => (h h2)⟩)⟩  
example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := ⟨fun ⟨x, hrpx⟩ => fun hr => ⟨x, hrpx hr⟩, fun h => byCases
  (fun hr : r => match h hr with 
  | ⟨x, px⟩ => ⟨x, λ _ => (px)⟩)
  (fun hnr: ¬ r => ⟨a, fun hr => False.elim (hnr hr)⟩)⟩ 

