import ChainSinz.Certificate

namespace ChainSinz.Examples
open LeanCNF.ResolutionBasics
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def witness1 : Certificate := ⟨#[], [(0,1,-2),(4,2,1),(5,3,-3)]⟩
theorem checked1 : witness1.check 1 = true := by decide +kernel
theorem refutes1 : ER (formula 1) (witness1.table 1) ∅ := Certificate.derives checked1
theorem counts1 : witness1.steps.length = 3 ∧ witness1.gates.size = 0 := ⟨rfl,rfl⟩

def witness2 : Certificate := ⟨#[(3,4),(-1,-2),(-15,1),(-15,3),(-1,-17),(-15,2),(-15,4),(-2,-20),(-16,-19),(18,21),(-18,-21),(-15,22)], [(12,16,-3),(52,13,-9),(14,17,-4),(54,15,-10),(53,55,13),(30,25,17),(27,29,17),(30,26,17),(59,4,1),(39,34,20),(36,38,20),(39,35,20),(63,8,2),(23,4,1),(65,58,3),(22,66,-15),(32,8,2),(68,62,4),(31,69,-15),(40,50,-22),(41,50,-22),(24,49,15),(73,71,16),(33,49,15),(75,72,19),(21,74,1),(77,76,2),(51,78,25),(57,19,1),(61,20,2),(45,80,-18),(82,81,-21),(60,46,18),(64,47,21),(18,84,-3),(86,85,-4),(87,56,14),(79,83,15),(89,42,-22),(48,88,24),(43,90,-23),(92,70,19),(93,91,-21),(44,90,-23),(95,67,16),(96,91,-18),(19,0,-1),(98,1,-5),(20,2,-2),(100,3,-6),(99,101,11),(102,58,-15),(103,94,-18),(104,23,16),(102,62,-15),(106,97,-21),(107,32,19),(105,5,-3),(109,6,1),(110,7,-7),(108,9,-4),(112,10,2),(113,11,-8),(111,114,12)]⟩
theorem checked2 : witness2.check 2 = true := by decide +kernel
theorem refutes2 : ER (formula 2) (witness2.table 2) ∅ := Certificate.derives checked2
theorem counts2 : witness2.steps.length = 64 ∧ witness2.gates.size = 12 := ⟨rfl,rfl⟩

end ChainSinz.Examples
