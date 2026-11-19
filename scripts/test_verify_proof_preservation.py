#!/usr/bin/env python3
"""Regression checks for mathematical declaration boundaries in the source audit."""

import unittest

from verify_proof_preservation import parse


BASELINE = """
namespace DLMF.Gamma
@[expose, dlmf 5.11.E4]
def coefficient : Nat → Nat
  | 0 => 1
  | n + 1 => coefficient n + 1
termination_by n => n

@[dlmf 5.11.E9]
theorem tagged : True := by trivial
end DLMF.Gamma
"""


def declarations(source):
    return {item["name"]: item for item in parse(source, "Example.lean")}


class DeclarationBoundaryTests(unittest.TestCase):
    def test_inserting_a_theorem_preserves_equation_definition(self):
        revised = BASELINE.replace(
            "@[dlmf 5.11.E9]", "theorem inserted : True := by trivial\n\n@[dlmf 5.11.E9]"
        )
        old = declarations(BASELINE)["DLMF.Gamma.coefficient"]
        new = declarations(revised)["DLMF.Gamma.coefficient"]
        self.assertEqual((old["head"], old["body"]), (new["head"], new["body"]))
        self.assertEqual(old["tags"], new["tags"])

    def test_changing_an_equation_is_still_detected(self):
        revised = BASELINE.replace("| 0 => 1", "| 0 => 2")
        self.assertNotEqual(
            declarations(BASELINE)["DLMF.Gamma.coefficient"]["head"],
            declarations(revised)["DLMF.Gamma.coefficient"]["head"],
        )

    def test_following_tag_belongs_to_following_theorem(self):
        parsed = declarations(BASELINE)
        self.assertEqual(parsed["DLMF.Gamma.coefficient"]["tags"], ["dlmf5.11.E4"])
        self.assertEqual(parsed["DLMF.Gamma.tagged"]["tags"], ["dlmf5.11.E9"])

    def test_explicit_definition_body_change_is_still_detected(self):
        source = "def value : Nat := 1\n@[simp] theorem marker : True := by trivial\n"
        revised = source.replace(":= 1", ":= 2")
        self.assertEqual(declarations(source)["value"]["head"],
                         declarations(revised)["value"]["head"])
        self.assertNotEqual(declarations(source)["value"]["body"],
                            declarations(revised)["value"]["body"])


if __name__ == "__main__":
    unittest.main()
