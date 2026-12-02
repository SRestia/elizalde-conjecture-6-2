import EllipticIdentities
import EllipticShape

namespace Elizalde.EllipticIdentities
open Elizalde.EllipticExpr Elizalde.EllipticData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem shape_o0_u : (table .plain [trimOperator operator_0]).degree .u = 0 := by
  rw [table_degree]
  decide +kernel
theorem shape_o0_s : (table .plain [trimOperator operator_0]).degree .s = 17 := by
  rw [table_degree]
  decide +kernel
theorem shape_o0_z : (table .plain [trimOperator operator_0]).degree .z = 18 := by
  rw [table_degree]
  decide +kernel
theorem shape_o1_u : (table .plain [trimOperator operator_1]).degree .u = 0 := by
  rw [table_degree]
  decide +kernel
theorem shape_o1_s : (table .plain [trimOperator operator_1]).degree .s = 18 := by
  rw [table_degree]
  decide +kernel
theorem shape_o1_z : (table .plain [trimOperator operator_1]).degree .z = 23 := by
  rw [table_degree]
  decide +kernel
theorem shape_o2_u : (table .plain [trimOperator operator_2]).degree .u = 0 := by
  rw [table_degree]
  decide +kernel
theorem shape_o2_s : (table .plain [trimOperator operator_2]).degree .s = 18 := by
  rw [table_degree]
  decide +kernel
theorem shape_o2_z : (table .plain [trimOperator operator_2]).degree .z = 24 := by
  rw [table_degree]
  decide +kernel
theorem shape_o3_u : (table .plain [trimOperator operator_3]).degree .u = 0 := by
  rw [table_degree]
  decide +kernel
theorem shape_o3_s : (table .plain [trimOperator operator_3]).degree .s = 18 := by
  rw [table_degree]
  decide +kernel
theorem shape_o3_z : (table .plain [trimOperator operator_3]).degree .z = 25 := by
  rw [table_degree]
  decide +kernel
theorem shape_o4_u : (table .plain [trimOperator operator_4]).degree .u = 0 := by
  rw [table_degree]
  decide +kernel
theorem shape_o4_s : (table .plain [trimOperator operator_4]).degree .s = 18 := by
  rw [table_degree]
  decide +kernel
theorem shape_o4_z : (table .plain [trimOperator operator_4]).degree .z = 26 := by
  rw [table_degree]
  decide +kernel
theorem shape_o5_u : (table .plain [trimOperator operator_5]).degree .u = 0 := by
  rw [table_degree]
  decide +kernel
theorem shape_o5_s : (table .plain [trimOperator operator_5]).degree .s = 18 := by
  rw [table_degree]
  decide +kernel
theorem shape_o5_z : (table .plain [trimOperator operator_5]).degree .z = 27 := by
  rw [table_degree]
  decide +kernel
theorem shape_b_u : (table .plain witness).degree .u = 23 := by
  rw [table_degree]
  decide +kernel
theorem shape_b_s : (table .plain witness).degree .s = 34 := by
  rw [table_degree]
  decide +kernel
theorem shape_b_z : (table .plain witness).degree .z = 62 := by
  rw [table_degree]
  decide +kernel
theorem shape_bu_u : (table .du witness).degree .u = 22 := by
  rw [table_degree]
  decide +kernel
theorem shape_bu_s : (table .du witness).degree .s = 34 := by
  rw [table_degree]
  decide +kernel
theorem shape_bu_z : (table .du witness).degree .z = 62 := by
  rw [table_degree]
  decide +kernel
theorem shape_p0_u : (table .plain num0).degree .u = 2 := by
  rw [table_degree]
  decide +kernel
theorem shape_p0_s : (table .plain num0).degree .s = 0 := by
  rw [table_degree]
  decide +kernel
theorem shape_p0_z : (table .plain num0).degree .z = 3 := by
  rw [table_degree]
  decide +kernel
theorem shape_p1_u : (table .plain num1).degree .u = 7 := by
  rw [table_degree]
  decide +kernel
theorem shape_p1_s : (table .plain num1).degree .s = 4 := by
  rw [table_degree]
  decide +kernel
theorem shape_p1_z : (table .plain num1).degree .z = 11 := by
  rw [table_degree]
  decide +kernel
theorem shape_p2_u : (table .plain num2).degree .u = 12 := by
  rw [table_degree]
  decide +kernel
theorem shape_p2_s : (table .plain num2).degree .s = 8 := by
  rw [table_degree]
  decide +kernel
theorem shape_p2_z : (table .plain num2).degree .z = 19 := by
  rw [table_degree]
  decide +kernel
theorem shape_p3_u : (table .plain num3).degree .u = 17 := by
  rw [table_degree]
  decide +kernel
theorem shape_p3_s : (table .plain num3).degree .s = 12 := by
  rw [table_degree]
  decide +kernel
theorem shape_p3_z : (table .plain num3).degree .z = 27 := by
  rw [table_degree]
  decide +kernel
theorem shape_p4_u : (table .plain num4).degree .u = 22 := by
  rw [table_degree]
  decide +kernel
theorem shape_p4_s : (table .plain num4).degree .s = 16 := by
  rw [table_degree]
  decide +kernel
theorem shape_p4_z : (table .plain num4).degree .z = 35 := by
  rw [table_degree]
  decide +kernel
theorem shape_p5_u : (table .plain num5).degree .u = 27 := by
  rw [table_degree]
  decide +kernel
theorem shape_p5_s : (table .plain num5).degree .s = 20 := by
  rw [table_degree]
  decide +kernel
theorem shape_p5_z : (table .plain num5).degree .z = 43 := by
  rw [table_degree]
  decide +kernel
theorem shape_d0_u : (table .dz num0).degree .u = 2 := by
  rw [table_degree]
  decide +kernel
theorem shape_d0_s : (table .dz num0).degree .s = 0 := by
  rw [table_degree]
  decide +kernel
theorem shape_d0_z : (table .dz num0).degree .z = 2 := by
  rw [table_degree]
  decide +kernel
theorem shape_d1_u : (table .dz num1).degree .u = 7 := by
  rw [table_degree]
  decide +kernel
theorem shape_d1_s : (table .dz num1).degree .s = 4 := by
  rw [table_degree]
  decide +kernel
theorem shape_d1_z : (table .dz num1).degree .z = 10 := by
  rw [table_degree]
  decide +kernel
theorem shape_d2_u : (table .dz num2).degree .u = 12 := by
  rw [table_degree]
  decide +kernel
theorem shape_d2_s : (table .dz num2).degree .s = 8 := by
  rw [table_degree]
  decide +kernel
theorem shape_d2_z : (table .dz num2).degree .z = 18 := by
  rw [table_degree]
  decide +kernel
theorem shape_d3_u : (table .dz num3).degree .u = 17 := by
  rw [table_degree]
  decide +kernel
theorem shape_d3_s : (table .dz num3).degree .s = 12 := by
  rw [table_degree]
  decide +kernel
theorem shape_d3_z : (table .dz num3).degree .z = 26 := by
  rw [table_degree]
  decide +kernel
theorem shape_d4_u : (table .dz num4).degree .u = 22 := by
  rw [table_degree]
  decide +kernel
theorem shape_d4_s : (table .dz num4).degree .s = 16 := by
  rw [table_degree]
  decide +kernel
theorem shape_d4_z : (table .dz num4).degree .z = 34 := by
  rw [table_degree]
  decide +kernel
end Elizalde.EllipticIdentities
