import Teorema209Phase191Signed

namespace Teorema209Phase191SignedVerificado

open MILO.CierreFamilia_5a_17_661.Bloque1

theorem teorema_209_phase191_signed (a : Nat) :
    gp h5_191 a = gp h5_191 (a % 8) ∨ gp h5_191 a = gn (gp h5_191 (a % 8)) :=
  phase191_signed a

/-- Motor 1: clasificación exacta de signo según a % 16 < 8 vs ≥ 8. -/
theorem motor1_regla_signo_mod16 (a : Nat) :
    (a % 16 < 8 → gp h5_191 a = gp h5_191 (a % 8)) ∧
    (8 ≤ a % 16 → gp h5_191 a = gn (gp h5_191 (a % 8))) := by
  constructor
  · intro hlt
    rw [phase191 a]
    have heq : a % 16 = a % 8 := by omega
    rw [heq]
  · intro hge
    rw [phase191 a]
    have heq : a % 16 = a % 8 + 8 := by omega
    rw [heq, gp_add, period191.1]; apply Prod.ext <;> simp [gm, gn]

/-- Motor 2: necesidad del signo en a = 8 (h5_191^8 = (-1,0) ≠ (1,0)). -/
theorem motor2_necesidad_signo_a8 :
    gp h5_191 8 ≠ gp h5_191 (8 % 8) ∧ gp h5_191 8 = gn (gp h5_191 (8 % 8)) := by
  decide

/-- Motor 3: invariancia proyectiva de paso 8 (gp h5_191 (a+8) = gn (gp h5_191 a)). -/
theorem motor3_semiperiodo_paso8 (a : Nat) :
    gp h5_191 (a + 8) = gn (gp h5_191 a) := by
  rw [gp_add, period191.1]; apply Prod.ext <;> simp [gm, gn]

theorem teorema_maestro_209 :
    (∀ a : Nat, gp h5_191 a = gp h5_191 (a % 8) ∨ gp h5_191 a = gn (gp h5_191 (a % 8))) ∧
    (∀ a : Nat, gp h5_191 (a + 8) = gn (gp h5_191 a)) ∧
    (gp h5_191 8 ≠ gp h5_191 (8 % 8)) :=
  ⟨teorema_209_phase191_signed, motor3_semiperiodo_paso8, motor2_necesidad_signo_a8.1⟩

#print axioms teorema_209_phase191_signed
#print axioms motor1_regla_signo_mod16
#print axioms motor2_necesidad_signo_a8
#print axioms motor3_semiperiodo_paso8
#print axioms teorema_maestro_209

end Teorema209Phase191SignedVerificado
