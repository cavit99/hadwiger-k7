module

public import Paper2.Surfaces.KleinFixedJumps
public import Paper2.Surfaces.TriangularDisks

/-! Finite certificates for the nonconforming splits of the first Klein mesh.
The row-major numbering uses label 32 for the second copy of the split
vertex. The 24 certificates record branch ownership, rooted branch trees
and witnesses for the 21 contacts. The orbit table is checked for
alternating six-bit masks. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set Function HegdeThomas

private def base : Fin 3 → Fin 32 :=
  ![0,
    1,
    4]

private def neighbourAt : Fin 3 → Fin 6 → Fin 32 :=
  ![![1,4,7,3,28,31],
    ![0,4,5,2,30,31],
    ![0,1,5,9,8,7]]

private def splitCentre : Fin 24 → Fin 32 :=
  ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4]

private def splitSide : Fin 24 → List (Fin 32) :=
  ![[1,3],
    [1,3,4],
    [1,3,4,28],
    [1,3,4,31],
    [1,4,7,28],
    [1,4,28],
    [1,7,28],
    [0,2],
    [0,2,4],
    [0,2,4,30],
    [0,2,4,31],
    [0,4,5,30],
    [0,4,30],
    [0,5,30],
    [0,1,5,8],
    [0,1,7,9],
    [0,1,8],
    [0,1,8,9],
    [0,1,9],
    [0,5,7,8],
    [0,5,7,9],
    [0,5,8],
    [0,5,9],
    [0,8]]

private def owner : Fin 24 → Fin 33 → Fin 7 :=
  ![![0,0,1,2,3,1,2,4,3,1,5,2,3,1,5,6,6,3,5,6,3,5,6,6,0,0,4,6,4,4,1,0,4],
    ![0,1,2,0,3,2,2,4,4,3,5,4,6,3,5,5,5,6,3,3,5,6,1,1,5,6,1,5,5,6,1,4,4],
    ![0,1,2,0,1,3,2,4,1,3,2,4,3,2,5,5,3,2,5,3,2,5,3,3,0,5,3,3,0,6,6,4,4],
    ![0,1,2,0,3,2,0,3,2,2,0,3,4,0,3,2,2,4,5,5,4,5,6,1,1,4,5,6,3,6,6,1,3],
    ![0,1,2,1,0,0,3,4,4,5,5,3,2,2,5,6,0,2,5,6,0,2,5,1,0,2,5,1,0,2,5,1,1],
    ![0,0,1,1,2,1,1,3,3,2,2,1,2,2,4,5,6,4,4,5,4,0,5,6,4,0,6,6,0,6,1,3,3],
    ![0,0,1,2,3,1,4,4,5,1,4,4,5,1,1,6,2,0,6,6,2,0,6,2,2,2,0,6,2,0,0,3,3],
    ![0,0,0,1,2,0,0,1,3,2,0,3,3,4,5,3,6,4,1,5,6,1,2,6,6,1,2,2,6,1,2,2,2],
    ![0,1,1,2,3,4,2,2,2,3,4,4,5,3,4,4,1,5,6,4,5,6,1,1,1,0,2,1,0,2,1,0,4],
    ![0,1,1,2,1,3,2,4,5,3,4,4,5,6,6,5,5,6,6,0,5,6,0,0,0,5,6,6,0,2,1,3,3],
    ![0,1,1,0,2,3,4,0,5,2,2,4,5,2,4,4,5,2,4,5,2,2,4,5,2,6,6,5,1,0,3,1,3],
    ![0,0,1,2,3,1,2,2,3,1,1,2,3,2,2,4,4,3,3,2,3,3,5,4,4,6,5,4,6,5,0,1,1],
    ![0,1,2,2,3,3,2,0,0,3,2,2,3,3,4,0,0,5,3,4,5,5,1,4,5,1,1,4,5,2,1,6,6],
    ![0,0,1,2,1,0,3,4,4,1,0,3,4,5,3,3,4,5,5,3,5,3,3,4,5,5,1,6,2,1,6,2,1],
    ![0,1,1,2,0,1,3,4,0,4,1,3,5,4,4,3,2,5,6,6,5,6,6,2,2,1,1,6,2,1,6,0,4],
    ![0,1,2,0,1,3,0,1,3,1,4,5,6,6,2,5,5,6,6,2,6,2,2,0,0,2,2,0,2,2,1,0,3],
    ![0,1,2,3,0,1,2,3,0,3,1,2,4,5,5,2,4,5,0,6,4,0,6,4,1,0,6,6,0,3,1,1,3],
    ![0,1,1,2,3,4,1,4,5,3,6,1,5,2,6,5,5,2,6,5,2,0,5,5,0,2,0,0,2,0,0,0,4],
    ![0,1,2,1,0,1,3,1,1,0,0,3,4,4,3,5,5,4,4,3,2,2,6,5,0,0,2,6,0,0,2,6,1],
    ![0,1,2,2,3,3,4,0,3,1,4,5,3,4,4,5,6,4,4,5,6,6,2,5,1,6,6,2,0,0,2,1,1],
    ![0,1,2,1,0,0,2,1,1,0,3,3,1,0,3,3,1,4,4,3,5,4,3,3,6,5,4,6,5,2,2,6,1],
    ![0,1,1,2,0,3,3,2,4,5,3,4,6,3,3,4,6,6,4,4,6,6,4,4,6,6,6,1,6,2,6,1,5],
    ![0,1,2,2,0,3,2,4,5,5,3,4,5,3,4,5,5,6,4,4,5,6,4,5,2,6,4,2,6,2,2,1,1],
    ![0,0,1,2,0,1,2,3,0,4,2,3,4,4,3,0,0,4,3,3,5,4,6,5,2,1,1,6,2,1,0,2,3]]

private def rank : Fin 24 → Fin 33 → ℕ :=
  ![![0,1,0,0,0,1,1,0,1,2,0,2,2,3,1,0,1,3,2,1,4,3,2,2,3,4,4,3,2,3,1,2,1],
    ![0,0,0,1,0,1,1,0,1,1,0,1,0,2,1,2,3,1,3,4,4,2,3,4,5,3,2,6,6,4,1,2,1],
    ![0,0,0,1,1,0,1,0,2,1,2,1,2,3,0,1,3,4,1,4,5,2,5,4,2,3,6,5,1,0,1,2,1],
    ![0,0,0,1,0,1,2,1,3,2,3,2,0,4,3,4,5,1,0,1,2,1,0,3,2,3,2,1,3,3,2,1,2],
    ![0,0,0,3,1,2,0,0,1,0,1,1,5,5,2,0,4,4,3,1,3,3,4,3,2,2,5,2,1,1,6,1,2],
    ![0,1,0,1,0,1,1,0,1,1,2,2,2,2,0,0,0,2,1,1,3,3,2,1,4,2,3,2,1,4,1,2,1],
    ![0,1,0,0,0,1,0,1,0,2,1,1,1,3,4,0,4,5,2,1,3,4,2,3,2,2,3,3,1,3,2,2,1],
    ![0,1,2,0,0,3,3,1,0,1,4,1,1,0,0,1,0,1,4,1,1,3,4,1,2,2,3,3,3,1,2,2,1],
    ![0,0,1,0,0,0,1,1,2,1,1,2,0,2,2,3,5,1,0,3,2,1,4,4,4,2,2,3,1,1,2,1,1],
    ![0,0,1,0,1,0,1,0,0,1,2,1,1,0,1,1,2,1,1,4,3,2,4,3,2,4,3,4,1,1,1,2,1],
    ![0,0,1,1,0,0,0,1,0,1,2,1,1,2,2,2,2,3,3,3,4,4,4,3,5,0,1,4,2,2,2,1,1],
    ![0,1,0,0,0,1,1,1,1,2,2,2,2,4,3,0,1,3,4,4,4,4,0,2,3,0,1,3,1,2,2,2,1],
    ![0,0,0,1,0,1,1,1,2,1,2,2,2,2,0,3,4,0,3,1,1,1,3,2,2,3,2,3,3,1,1,0,1],
    ![0,1,0,0,2,2,0,0,1,3,3,1,2,0,2,2,3,1,1,3,2,5,4,4,3,3,2,0,1,1,1,2,1],
    ![0,0,1,0,1,1,0,0,2,2,2,1,0,3,4,2,4,1,0,1,2,1,1,3,2,3,3,2,1,2,3,1,1],
    ![0,0,0,1,1,0,2,2,2,2,0,0,0,1,5,1,2,1,2,4,2,3,3,3,2,2,2,2,2,1,1,1,1],
    ![0,0,0,0,1,1,1,1,2,3,2,2,0,0,1,3,1,1,4,0,2,3,1,2,2,2,2,2,1,1,1,1,2],
    ![0,0,1,0,0,0,2,2,0,1,0,3,1,5,1,1,2,4,2,2,3,4,3,3,2,2,3,2,1,3,2,1,1],
    ![0,0,0,4,1,1,0,3,3,2,3,1,0,1,2,0,1,1,2,3,4,3,0,2,2,2,2,1,1,2,1,2,2],
    ![0,0,0,1,0,1,0,1,1,2,1,0,2,2,2,1,0,3,3,2,1,2,3,3,2,2,3,2,1,2,1,1,1],
    ![0,0,0,4,1,2,1,3,2,2,0,1,3,3,1,2,4,0,1,2,0,1,3,3,0,1,2,1,2,1,1,1,1],
    ![0,0,1,0,1,0,1,1,0,0,1,1,0,2,2,1,1,1,3,2,2,2,3,3,3,3,3,2,4,1,4,1,1],
    ![0,0,0,1,1,0,1,0,0,1,1,1,1,2,2,1,2,0,3,3,3,1,4,3,3,2,5,2,3,1,1,1,1],
    ![0,1,0,0,1,1,1,0,2,0,2,1,1,1,2,3,4,2,3,3,0,3,0,1,2,2,2,1,1,1,2,2,1]]

private def pred : Fin 24 → Fin 33 → Fin 33 :=
  ![![0,0,2,3,4,2,3,7,4,5,10,6,8,9,10,15,15,12,14,15,17,18,19,16,31,24,29,23,32,28,2,1,7],
    ![0,1,2,0,4,2,2,7,7,4,10,7,12,9,10,14,15,12,13,18,16,17,26,22,20,21,30,24,24,25,1,32,7],
    ![0,1,2,0,1,5,2,7,4,5,6,7,9,10,14,14,12,13,14,16,17,18,19,16,28,21,22,23,0,29,29,32,7],
    ![0,1,2,0,4,2,3,4,9,5,6,7,12,10,11,8,15,12,18,18,17,18,22,24,31,20,21,22,32,30,27,1,7],
    ![0,1,2,32,0,4,6,7,7,9,9,6,17,17,10,15,20,21,14,15,24,25,18,27,28,29,22,31,0,2,26,1,31],
    ![0,0,2,2,4,2,2,7,7,4,9,6,9,9,14,15,16,18,14,15,17,25,19,16,20,28,27,23,0,26,2,32,7],
    ![0,0,2,3,4,2,6,6,8,5,6,6,8,9,13,15,20,21,19,15,24,26,19,24,28,28,30,22,3,30,1,32,4],
    ![0,0,1,3,4,2,2,3,8,4,5,8,8,13,14,8,16,13,21,14,16,25,26,16,20,29,30,30,24,3,32,32,4],
    ![0,1,1,3,4,5,3,3,7,4,5,10,12,9,10,11,23,12,18,14,17,18,27,27,27,28,29,30,0,3,2,0,5],
    ![0,1,1,3,1,5,3,7,8,5,11,7,8,13,13,8,12,13,13,23,16,17,23,24,28,20,21,26,0,3,1,32,5],
    ![0,1,1,0,4,5,6,0,8,4,9,6,8,9,11,11,12,13,14,16,17,17,18,16,20,25,25,23,31,3,32,1,5],
    ![0,0,2,3,4,2,3,3,4,5,5,6,8,14,11,15,15,12,17,14,17,17,22,16,23,25,22,23,25,26,1,32,2],
    ![0,1,2,2,4,4,2,0,7,4,6,6,9,9,14,8,15,17,13,14,17,17,26,19,20,26,30,23,24,2,1,31,31],
    ![0,0,2,3,32,1,6,7,7,4,5,6,8,13,11,11,12,13,13,14,17,22,19,16,20,20,29,27,3,2,27,28,2],
    ![0,1,1,3,0,1,6,7,4,32,5,6,12,9,13,11,23,12,18,18,17,18,18,24,28,29,29,22,3,2,27,0,7],
    ![0,1,2,0,1,5,3,4,32,4,10,11,12,12,19,11,15,12,13,22,17,25,26,24,31,29,29,31,29,2,1,0,5],
    ![0,1,2,3,0,1,2,3,4,32,5,6,12,13,13,11,12,13,21,19,16,25,19,16,31,28,22,22,0,3,1,1,7],
    ![0,1,1,3,4,5,2,32,8,4,10,6,8,17,10,8,12,20,14,15,25,26,19,16,31,28,27,31,3,30,31,0,5],
    ![0,1,2,7,0,1,6,32,32,4,9,6,12,12,11,15,15,12,13,14,21,26,22,16,28,28,30,22,0,28,2,27,5],
    ![0,1,2,2,4,4,6,0,4,32,6,11,8,10,10,11,16,13,13,15,16,20,27,19,31,20,21,30,0,28,2,1,1],
    ![0,1,2,7,0,4,2,8,32,4,10,10,8,9,10,11,12,17,17,14,20,17,19,19,24,20,21,24,25,2,2,24,1],
    ![0,1,1,3,0,5,5,3,8,9,5,8,12,10,10,8,12,12,19,15,16,17,19,19,20,20,21,31,24,3,26,1,9],
    ![0,1,2,2,0,5,2,7,8,8,5,7,8,10,11,8,12,17,14,14,16,17,18,16,27,21,22,30,25,2,2,1,1],
    ![0,0,2,3,0,2,3,7,4,9,6,7,9,9,11,8,15,12,14,14,20,17,22,20,28,29,29,22,3,2,1,28,7]]

private def root : Fin 24 → Fin 7 → Fin 33 :=
  ![![0,2,3,4,7,10,15],
    ![0,1,2,4,7,10,12],
    ![0,1,2,5,7,14,29],
    ![0,1,2,4,12,18,22],
    ![0,1,2,6,7,9,15],
    ![0,2,4,7,14,15,16],
    ![0,2,3,4,6,8,15],
    ![0,3,4,8,13,14,16],
    ![0,1,3,4,5,12,18],
    ![0,1,3,5,7,8,13],
    ![0,1,4,5,6,8,25],
    ![0,2,3,4,15,22,25],
    ![0,1,2,4,14,17,31],
    ![0,2,3,6,7,13,27],
    ![0,1,3,6,7,12,18],
    ![0,1,2,5,10,11,12],
    ![0,1,2,3,12,13,19],
    ![0,1,3,4,5,8,10],
    ![0,1,2,6,12,15,22],
    ![0,1,2,4,6,11,16],
    ![0,1,2,10,17,20,24],
    ![0,1,3,5,8,9,12],
    ![0,1,2,5,7,8,17],
    ![0,2,3,7,9,20,22]]

private def contact : Fin 24 → Fin 21 → Fin 33 × Fin 33 :=
  ![![(1,2),(0,3),(1,4),(0,32),(25,21),(24,23),(2,3),(5,4),(2,29),(5,10),(30,27),(11,8),(3,7),(6,10),(11,15),(4,7),(17,18),(8,15),(26,21),(26,22),(14,15)],
    ![(0,1),(3,2),(0,4),(0,32),(3,28),(3,29),(1,2),(1,4),(1,31),(22,27),(22,21),(5,4),(6,7),(5,10),(2,29),(4,7),(9,10),(9,12),(8,15),(8,12),(15,12)],
    ![(0,1),(3,2),(24,23),(0,32),(24,25),(3,29),(1,2),(1,5),(1,31),(8,15),(1,30),(2,5),(6,7),(10,14),(2,29),(27,31),(12,15),(26,29),(11,14),(31,30),(25,29)],
    ![(0,1),(3,2),(0,4),(13,12),(13,18),(3,29),(1,2),(1,4),(23,20),(23,19),(1,30),(5,4),(8,12),(15,19),(2,29),(28,25),(14,18),(28,29),(17,18),(25,29),(18,22)],
    ![(0,1),(5,2),(5,6),(0,7),(4,9),(16,15),(1,2),(3,6),(3,7),(1,30),(23,19),(2,6),(12,8),(2,30),(12,15),(6,7),(6,10),(11,15),(8,9),(8,15),(14,15)],
    ![(1,2),(0,4),(0,32),(21,17),(21,22),(21,26),(5,4),(3,7),(11,14),(11,15),(2,29),(4,7),(10,14),(12,15),(12,16),(31,24),(8,15),(31,27),(14,15),(17,16),(15,16)],
    ![(1,2),(0,28),(0,32),(0,7),(17,12),(17,18),(2,3),(5,4),(2,6),(9,8),(13,18),(3,32),(3,6),(16,12),(16,15),(4,7),(4,8),(31,27),(7,8),(11,15),(8,15)],
    ![(0,3),(0,4),(6,11),(10,13),(10,14),(0,28),(7,4),(7,8),(18,13),(18,14),(3,28),(4,8),(9,13),(22,19),(22,23),(12,13),(11,14),(12,16),(13,14),(17,16),(19,16)],
    ![(0,1),(0,3),(0,4),(31,32),(25,20),(25,21),(2,3),(1,4),(1,32),(16,12),(22,18),(7,4),(6,5),(8,12),(26,21),(4,5),(9,12),(13,18),(15,12),(14,18),(17,18)],
    ![(0,1),(0,3),(0,31),(0,7),(19,15),(19,14),(2,3),(1,32),(4,7),(4,8),(30,26),(6,5),(3,7),(29,25),(29,26),(5,10),(9,8),(9,13),(7,8),(10,13),(12,13)],
    ![(0,1),(0,4),(29,30),(3,6),(7,8),(29,25),(1,4),(1,32),(2,6),(31,27),(28,25),(4,5),(10,6),(4,8),(20,25),(5,6),(30,27),(30,26),(11,8),(22,26),(27,26)],
    ![(0,31),(0,3),(0,4),(30,27),(30,26),(0,28),(2,3),(5,4),(31,24),(2,29),(31,28),(7,4),(11,15),(3,29),(3,28),(8,15),(18,22),(20,25),(23,22),(24,25),(26,25)],
    ![(0,1),(0,3),(0,4),(15,14),(0,28),(0,31),(25,29),(1,4),(22,19),(22,21),(1,32),(2,5),(10,14),(3,28),(2,32),(13,14),(12,17),(5,32),(23,20),(27,31),(24,31)],
    ![(0,4),(0,3),(5,6),(0,7),(10,13),(1,30),(2,3),(2,6),(4,7),(9,13),(2,30),(3,6),(3,7),(28,24),(31,27),(6,7),(14,13),(22,27),(12,13),(23,27),(24,27)],
    ![(0,1),(0,3),(8,11),(0,7),(8,12),(31,27),(2,3),(2,6),(5,9),(25,20),(1,30),(3,6),(3,7),(16,12),(16,19),(6,7),(15,12),(15,19),(9,12),(13,18),(17,18)],
    ![(0,1),(0,28),(6,5),(6,10),(6,11),(23,20),(1,2),(1,5),(9,10),(7,11),(9,12),(2,5),(14,10),(14,11),(14,13),(5,10),(8,11),(8,12),(10,11),(10,13),(15,12)],
    ![(0,1),(8,11),(0,3),(8,12),(18,13),(18,19),(1,2),(5,9),(24,20),(10,13),(24,27),(2,3),(15,12),(11,14),(15,19),(9,12),(9,13),(29,26),(12,13),(16,19),(14,19)],
    ![(0,1),(0,3),(0,4),(0,7),(21,22),(21,18),(2,3),(1,4),(1,5),(11,8),(6,10),(13,9),(3,7),(13,12),(13,10),(4,32),(4,8),(9,10),(7,8),(5,10),(15,14)],
    ![(0,1),(24,20),(10,6),(9,12),(24,23),(0,31),(1,2),(3,6),(8,12),(8,15),(1,31),(2,6),(20,17),(20,16),(21,22),(14,13),(11,15),(19,22),(12,15),(18,22),(23,22)],
    ![(0,1),(0,3),(0,4),(7,6),(7,11),(28,25),(1,2),(1,5),(9,10),(24,23),(24,20),(2,5),(2,6),(22,19),(22,21),(5,6),(8,11),(12,16),(6,11),(17,16),(15,16)],
    ![(0,1),(5,2),(5,10),(13,17),(0,28),(0,31),(1,2),(7,11),(12,17),(3,28),(1,31),(6,10),(29,26),(29,25),(30,27),(14,18),(23,20),(22,27),(17,20),(26,27),(20,24)],
    ![(0,1),(0,3),(4,5),(4,8),(4,32),(0,28),(2,3),(1,5),(27,22),(1,32),(1,30),(3,6),(7,8),(7,32),(3,28),(6,11),(5,9),(13,12),(8,9),(8,12),(9,12)],
    ![(0,1),(0,3),(4,5),(0,7),(4,9),(0,28),(1,2),(1,5),(32,7),(32,8),(31,28),(2,5),(3,7),(24,20),(3,28),(10,11),(5,9),(13,17),(7,8),(18,17),(12,17)],
    ![(1,2),(0,3),(0,7),(8,9),(16,20),(30,27),(2,3),(5,32),(5,9),(25,20),(26,22),(3,7),(10,9),(24,20),(24,27),(14,13),(19,23),(18,22),(17,20),(21,22),(23,22)]]

private structure Orbit where
  caseId : Fin 24
  step : Fin 8
  a : Bool
  b : Bool
  flip : Bool

private def orbit : Fin 3 → Fin 64 → Orbit :=
  ![![⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨4,4,true,false,true⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨4,0,true,false,true⟩,⟨1,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨1,4,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨4,4,false,false,true⟩,⟨2,0,true,false,true⟩,⟨5,0,false,false,false⟩,
      ⟨3,0,false,false,true⟩,⟨6,0,false,false,false⟩,⟨1,0,true,false,true⟩,⟨4,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨1,4,true,false,false⟩,⟨5,0,true,false,true⟩,⟨2,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨3,4,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨3,4,false,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨2,0,false,false,true⟩,⟨5,0,true,false,false⟩,⟨1,4,true,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨4,0,false,false,true⟩,⟨1,0,true,false,false⟩,⟨6,0,false,false,true⟩,⟨3,0,false,false,false⟩,
      ⟨5,0,false,false,true⟩,⟨2,0,true,false,false⟩,⟨4,4,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨1,4,false,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨1,0,false,false,true⟩,⟨4,0,true,false,false⟩,⟨0,0,false,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨4,4,true,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩],
    ![⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨11,0,true,true,true⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨7,0,false,false,false⟩,⟨11,0,true,false,true⟩,⟨8,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨8,0,false,true,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨11,0,false,true,true⟩,⟨9,0,false,true,true⟩,⟨12,0,false,false,false⟩,
      ⟨10,0,false,false,true⟩,⟨13,0,false,false,false⟩,⟨8,0,true,false,true⟩,⟨11,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨8,0,true,true,false⟩,⟨12,0,true,false,true⟩,⟨9,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨10,0,false,true,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨10,0,false,true,true⟩,⟨0,0,false,false,false⟩,
      ⟨9,0,false,false,true⟩,⟨12,0,true,false,false⟩,⟨8,0,true,true,true⟩,⟨0,0,false,false,false⟩,
      ⟨11,0,false,false,true⟩,⟨8,0,true,false,false⟩,⟨13,0,false,false,true⟩,⟨10,0,false,false,false⟩,
      ⟨12,0,false,false,true⟩,⟨9,0,false,true,false⟩,⟨11,0,false,true,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨8,0,false,true,true⟩,⟨0,0,false,false,false⟩,
      ⟨8,0,false,false,true⟩,⟨11,0,true,false,false⟩,⟨7,0,false,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨11,0,true,true,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩],
    ![⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨15,7,true,false,true⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨20,7,true,false,true⟩,⟨19,0,false,false,true⟩,⟨18,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨22,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨23,0,false,false,false⟩,⟨20,0,false,false,true⟩,⟨16,0,false,false,false⟩,
      ⟨15,0,false,false,true⟩,⟨21,0,false,false,false⟩,⟨22,7,true,false,false⟩,⟨14,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨16,7,true,false,false⟩,⟨18,7,true,false,false⟩,⟨17,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨14,7,true,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨14,7,true,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨17,0,false,false,true⟩,⟨18,7,true,false,true⟩,⟨16,7,true,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨14,0,false,false,true⟩,⟨22,7,true,false,true⟩,⟨21,0,false,false,true⟩,⟨15,0,false,false,false⟩,
      ⟨16,0,false,false,true⟩,⟨20,0,false,false,false⟩,⟨23,0,false,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨22,0,false,false,true⟩,⟨0,0,false,false,false⟩,
      ⟨18,0,false,false,true⟩,⟨19,0,false,false,false⟩,⟨20,7,true,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨15,7,true,false,false⟩,⟨0,0,false,false,false⟩,
      ⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩,⟨0,0,false,false,false⟩]]

private def slot (x : Fin 33) : Option (Fin 32) :=
  if h : x.val < 32 then some ⟨x.val,h⟩ else none

private theorem slot_injective : Function.Injective slot := by decide

private def splitAdj (i : Fin 24) : Option (Fin 32) → Option (Fin 32) → Prop
  | some a, some b => fixedMeshGraph.Adj a b ∧
      (a = splitCentre i → b ∈ splitSide i) ∧ (b = splitCentre i → a ∈ splitSide i)
  | some a, none | none, some a => a = splitCentre i ∨
      fixedMeshGraph.Adj (splitCentre i) a ∧ a ∉ splitSide i
  | none, none => False

private def exampleGraph (i : Fin 24) : SimpleGraph (Fin 33) where
  Adj x y := splitAdj i (slot x) (slot y)
  symm := ⟨by
    intro x y h
    change splitAdj i (slot x) (slot y) at h
    cases hx : slot x <;> cases hy : slot y <;> simp only [hx,hy,splitAdj] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨by
    intro x h
    change splitAdj i (slot x) (slot x) at h
    cases hx : slot x with
    | none => simp [hx,splitAdj] at h
    | some a =>
      have ha : splitAdj i (some a) (some a) := by simpa only [hx] using h
      exact ha.1.ne rfl⟩

private instance (i : Fin 24) : DecidableRel (exampleGraph i).Adj := fun x y => by
  change Decidable (splitAdj i (slot x) (slot y))
  cases slot x <;> cases slot y <;> unfold splitAdj <;> infer_instance

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
private def certificate (i : Fin 24) : MinorCertificate (clique 7) (exampleGraph i) where
  owner := owner i
  root := root i
  rank := rank i
  root_owned := (show ∀ i k, owner i (root i k) = k by decide) i
  step := by
    have ok : ∀ i v, v ≠ root i (owner i v) →
        owner i (pred i v) = owner i v ∧ rank i (pred i v) < rank i v ∧
        (exampleGraph i).Adj (pred i v) v := by decide
    exact fun v hv => ⟨pred i v,ok i v hv⟩
  contact := by
    have ok : ∀ i a b, a < b → ∃ k : Fin 21,
        owner i (contact i k).1 = a ∧ owner i (contact i k).2 = b ∧
        (exampleGraph i).Adj (contact i k).1 (contact i k).2 := by decide
    intro a b h
    rcases lt_or_gt_of_ne (show a ≠ b from h) with h | h
    · obtain ⟨k,ha,hb,hab⟩ := ok i a b h
      exact ⟨(contact i k).1,(contact i k).2,ha,hb,hab⟩
    · obtain ⟨k,hb,ha,hab⟩ := ok i b a h
      exact ⟨(contact i k).2,(contact i k).1,ha,hb,hab.symm⟩

private def Alternates (colour : Fin 6 → Bool) : Prop :=
  ∃ i j k l, i < j ∧ j < k ∧ k < l ∧
    colour i = colour k ∧ colour j = colour l ∧ colour i ≠ colour j

private instance (colour : Fin 6 → Bool) : Decidable (Alternates colour) := by
  unfold Alternates
  infer_instance

private def maskColour (m : Fin 64) (i : Fin 6) : Bool := m.val.testBit i.val

private def mask (colour : Fin 6 → Bool) : Fin 64 :=
  ⟨(if colour 0 then 1 else 0) + (if colour 1 then 2 else 0) +
    (if colour 2 then 4 else 0) + (if colour 3 then 8 else 0) +
    (if colour 4 then 16 else 0) + (if colour 5 then 32 else 0), by
    have bound (i : Fin 6) (n : ℕ) : (if colour i then n else 0) ≤ n := by
      split <;> omega
    have := bound 0 1
    have := bound 1 2
    have := bound 2 4
    have := bound 3 8
    have := bound 4 16
    have := bound 5 32
    omega⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem mask_read (colour : Fin 6 → Bool) :
    ∀ i, maskColour (mask colour) i = colour i :=
  (show ∀ (colour : Fin 6 → Bool) i, maskColour (mask colour) i = colour i by decide) colour

private def Orbit.perm (q : Orbit) : Fin 32 → Fin 32 := fixedMeshSymmetry q.step q.a q.b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem orbit_check : ∀ r m, Alternates (maskColour m) →
    let q := orbit r m
    q.perm (splitCentre q.caseId) = base r ∧
      ∀ i, neighbourAt r i ∈ (splitSide q.caseId).map q.perm ↔ maskColour m i = !q.flip := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem base_cover : ∀ u : Fin 32, ∃ (r : Fin 3) (k : Fin 8) (a b : Bool),
    fixedMeshSymmetry k a b (base r) = u := by decide

private theorem neighbours_are_complete : ∀ r x,
    fixedMeshGraph.Adj (base r) x ↔ ∃ i, neighbourAt r i = x := by decide

private theorem neighbours_injective : ∀ r, Function.Injective (neighbourAt r) := by decide

private instance : DecidableRel LinkAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private theorem neighbour_link : ∀ r i k,
    fixedMeshGraph.Adj (neighbourAt r i) (neighbourAt r k) ↔ LinkAdj i k := by decide

private theorem not_first_of_second_edge {V : Type} {G : SimpleGraph V} {v x : V}
    (S : Split G v) (h : S.graph.Adj none (some x)) (hx : x ≠ v) : x ∉ S.first := by
  have old {a b : V} (hab : G.Adj a b) (ha : none = S.endpoint a b)
      (hb : some x = S.endpoint b a) : x ∉ S.first := by
    have hav : a = v := by
      by_contra hn
      rw [S.endpoint_of_ne hn] at ha
      cases ha
    subst a
    rw [S.endpoint_of_ne hab.ne.symm] at hb
    cases hb
    intro hs
    rw [S.endpoint_of_first hs] at ha
    cases ha
  rcases h with h | ⟨_, (⟨a,b,hab,ha,hb⟩ | ⟨a,b,hab,ha,hb⟩)⟩
  · rcases h with h | ⟨_, ⟨h,_⟩ | ⟨h,_⟩⟩
    · exact h.elim
    · cases h
    · exact (hx (Option.some.inj h)).elim
  · exact old hab ha hb
  · exact old hab.symm hb ha

private theorem alternating_of_nonconforming {V : Type} [Finite V] {G : SimpleGraph V} {v : V}
    (S : Split G v) (q : Fin 6 ≃ G.neighborSet v)
    (hq : ∀ i k, G.Adj (q i).val (q k).val ↔ LinkAdj i k)
    (hn : ¬ S.Conforming (TriangularDisks G)) :
    let colour (i : Fin 6) := @decide ((q i).val ∈ S.first) (Classical.propDecidable _)
    Alternates colour := by
  obtain ⟨i,j,k,l,hij,hjk,hkl,a,b,hab,ha,hb,hai,hbj,hak,hbl⟩ :=
    nonconforming_split_has_alternating_arms S q hq hn
  refine ⟨i,j,k,l,hij,hjk,hkl,?_⟩
  have first {p : Fin 6} (hp : S.graph.Adj (some v) (some (q p).val)) :=
    S.first_edge_iff.mp hp
  have second {p : Fin 6} (hp : S.graph.Adj none (some (q p).val)) :=
    not_first_of_second_edge S hp (q p).property.ne.symm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · simp [first hai,second hbj,first hak,second hbl]
  · simp [second hai,first hbj,second hak,first hbl]
  · exact (hab rfl).elim

private theorem transfer_example {v : Fin 4 × Fin 8}
    (S : Split (kleinMesh 4) v) (i : Fin 24) (f : Fin 32 → Fin 4 × Fin 8)
    (hf : Function.Injective f) (hcentre : f (splitCentre i) = v)
    (hmap : ∀ a b, fixedMeshGraph.Adj a b → (kleinMesh 4).Adj (f a) (f b))
    (flip : Bool) (hside : ∀ a, fixedMeshGraph.Adj (splitCentre i) a →
      (f a ∈ S.first ↔ if flip then a ∉ splitSide i else a ∈ splitSide i)) :
    HasK7Minor S.graph := by
  classical
  let swap : Option (Fin 4 × Fin 8) ≃ Option (Fin 4 × Fin 8) :=
    if flip then Equiv.swap (some v) none else Equiv.refl _
  let map : Option (Fin 32) → Option (Fin 4 × Fin 8) := swap ∘ Option.map f
  have hinj : Function.Injective map := swap.injective.comp (by
    intro x y he
    cases x <;> cases y
    · rfl
    · cases he
    · cases he
    · exact congrArg some (hf (Option.some.inj he)))
  have map_first : map (some (splitCentre i)) = if flip then none else some v := by
    cases flip <;> simp [map,swap,hcentre]
  have map_second : map none = if flip then some v else none := by
    cases flip <;> simp [map,swap]
  have map_other {x : Fin 32} (hx : x ≠ splitCentre i) : map (some x) = some (f x) := by
    have hne : f x ≠ v := fun h => hx (hf (h.trans hcentre.symm))
    cases flip <;> simp [map,swap,Equiv.swap_apply_of_ne_of_ne,hne]
  have baseAdj {a : Fin 32} (ha : fixedMeshGraph.Adj (splitCentre i) a) :
      (kleinMesh 4).Adj v (f a) := hcentre ▸ hmap _ _ ha
  have centre_link : S.graph.Adj (some v) none :=
    Or.inl (Or.inr ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩)
  have first {a : Fin 32} (ha : fixedMeshGraph.Adj (splitCentre i) a)
      (hs : a ∈ splitSide i) : S.graph.Adj (map (some (splitCentre i))) (map (some a)) := by
    rw [map_first,map_other ha.ne.symm]
    cases hflip : flip
    · exact S.first_edge ((hside a ha).mpr (by simpa [hflip] using hs))
    · refine S.second_edge (baseAdj ha) (fun h => ?_)
      have hn : a ∉ splitSide i := by simpa [hflip] using (hside a ha).mp h
      exact hn hs
  have second {a : Fin 32} (ha : fixedMeshGraph.Adj (splitCentre i) a)
      (hs : a ∉ splitSide i) : S.graph.Adj (map none) (map (some a)) := by
    rw [map_second,map_other ha.ne.symm]
    cases hflip : flip
    · exact S.second_edge (baseAdj ha) (fun h => hs (by simpa [hflip] using (hside a ha).mp h))
    · exact S.first_edge ((hside a ha).mpr (by simpa [hflip] using hs))
  have mid : S.graph.Adj (map (some (splitCentre i))) (map none) := by
    rw [map_first,map_second]
    cases flip
    · exact centre_link
    · exact centre_link.symm
  have respects : ∀ a b, splitAdj i a b → S.graph.Adj (map a) (map b) := by
    rintro (_ | a) (_ | b) h
    · exact h.elim
    · rcases h with rfl | ⟨hb,hs⟩
      · exact mid.symm
      · exact second hb hs
    · rcases h with rfl | ⟨ha,hs⟩
      · exact mid
      · exact (second ha hs).symm
    · by_cases ha : a = splitCentre i
      · subst a
        exact first h.1 (h.2.1 rfl)
      by_cases hb : b = splitCentre i
      · subst b
        exact (first h.1.symm (h.2.2 rfl)).symm
      rw [map_other ha,map_other hb]
      have hAdj := S.adj_endpoint (hmap _ _ h.1)
      rwa [S.endpoint_of_ne (fun h => ha (hf (h.trans hcentre.symm))),
        S.endpoint_of_ne (fun h => hb (hf (h.trans hcentre.symm)))] at hAdj
  let hom : exampleGraph i →g S.graph := ⟨map ∘ slot, fun {a b} h => respects (slot a) (slot b) h⟩
  exact ⟨(certificate i).model.comp (MinorModel.ofHom hom (hinj.comp slot_injective))⟩

/-- Each nonconforming split of the four-column Klein mesh contains
a complete minor of order seven. -/
theorem fixed_mesh_split_hasK7Minor {v : Fin 4 × Fin 8}
    (S : Split (kleinMesh 4) v) (hn : ¬ S.Conforming (TriangularDisks (kleinMesh 4))) :
    HasK7Minor S.graph := by
  classical
  obtain ⟨u,rfl⟩ := fixedMeshNumbering.surjective v
  obtain ⟨r,k,a,b,hr⟩ := base_cover u
  let f := fixedMeshNumbering ∘ fixedMeshSymmetry k a b
  have hf : Function.Injective f := fixedMeshNumbering.injective.comp (fixedMeshSymmetry_injective k a b)
  have hf' : Function.Surjective f :=
    fixedMeshNumbering.surjective.comp (Finite.surjective_of_injective (fixedMeshSymmetry_injective k a b))
  have hmap (x y : Fin 32) : (kleinMesh 4).Adj (f x) (f y) ↔ fixedMeshGraph.Adj x y :=
    fixedMeshSymmetry_preserves k a b x y
  have hr' : f (base r) = fixedMeshNumbering u := congrArg fixedMeshNumbering hr
  let q' (n : Fin 6) : (kleinMesh 4).neighborSet (fixedMeshNumbering u) :=
    ⟨f (neighbourAt r n), hr' ▸ (hmap _ _).mpr ((neighbours_are_complete _ _).mpr ⟨n,rfl⟩)⟩
  let q := Equiv.ofBijective q' ⟨fun _ _ h =>
      neighbours_injective r (hf (congrArg Subtype.val h)), by
    intro x
    obtain ⟨z,hz⟩ := hf' x.val
    have hadj : fixedMeshGraph.Adj (base r) z := (hmap _ _).mp (by rw [hr',hz]; exact x.property)
    obtain ⟨n,hn⟩ := (neighbours_are_complete r z).mp hadj
    exact ⟨n,Subtype.ext ((congrArg f hn).trans hz)⟩⟩
  let colour (n : Fin 6) : Bool := decide ((q n).val ∈ S.first)
  have hq (p s : Fin 6) : (kleinMesh 4).Adj (q p).val (q s).val ↔ LinkAdj p s :=
    (hmap _ _).trans (neighbour_link r p s)
  have hc : Alternates colour := alternating_of_nonconforming S q hq hn
  have hm : maskColour (mask colour) = colour := funext (mask_read colour)
  let O := orbit r (mask colour)
  have hO := orbit_check r (mask colour) (hm.symm ▸ hc)
  change O.perm (splitCentre O.caseId) = base r ∧ _ at hO
  have hOg : Function.Injective O.perm := fixedMeshSymmetry_injective O.step O.a O.b
  have hOmap := fixedMeshSymmetry_preserves O.step O.a O.b
  refine transfer_example S O.caseId (f ∘ O.perm) (hf.comp hOg)
    ((congrArg f hO.1).trans hr') (fun x y h => (hmap _ _).mpr ((hOmap x y).mpr h)) O.flip ?_
  intro x hx
  have hNx : fixedMeshGraph.Adj (base r) (O.perm x) := by
    rw [← hO.1]
    exact (hOmap _ _).mpr hx
  obtain ⟨n,hn⟩ := (neighbours_are_complete _ _).mp hNx
  have hnO := hO.2 n
  have hmem : O.perm x ∈ (splitSide O.caseId).map O.perm ↔ x ∈ splitSide O.caseId := by
    rw [List.mem_map]
    exact ⟨fun ⟨y,hy,he⟩ => hOg he ▸ hy,fun h => ⟨x,h,rfl⟩⟩
  have hval : (q n).val = f (O.perm x) := congrArg f hn
  change neighbourAt r n ∈ List.map O.perm (splitSide O.caseId) ↔
    maskColour (mask colour) n = !O.flip at hnO
  rw [hn,hmem,mask_read] at hnO
  have hdec : colour n = decide (f (O.perm x) ∈ S.first) := by
    change decide ((q n).val ∈ S.first) = _
    rw [hval]
  rw [hdec] at hnO
  cases hflip : O.flip
  · simpa [hflip] using hnO.symm
  · simpa [hflip] using (not_congr hnO).symm

end Paper2.Surfaces.KleinSquareMesh
