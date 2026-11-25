"""Check relocation of a pointer and preservation of an identical scalar bit pattern."""
import struct
import unittest

from compare_october_object_paths import FILE_HEADER, predict_rebuild, verify_relocation

BASE = 0x300000000000
ORIGINAL = '/old/YM/One.lean'
REBUILT = '/new/longer/local/source/YM/One.lean'


def fixture(path, scalar=None):
    # Create a path string, an array pointing to the string, and an enclosing constructor.
    raw = path.encode() + b'\0'
    encoded = struct.pack('<iHBBQQQ', 0, 1, 0, 249, len(raw), len(raw), len(path)) + raw
    encoded = encoded.ljust((len(encoded) + 7) // 8 * 8, b'\0')
    array_at = BASE + 96 + len(encoded)
    array = struct.pack('<iHBBQQQ', 0, 1, 0, 246, 1, 1, BASE + 96)
    root_at = array_at + len(array)
    # The scalar may have exactly the same bits as a genuine old pointer.
    root = struct.pack('<iHBBQQ', 0, 24, 1, 0, array_at, array_at if scalar is None else scalar)
    return FILE_HEADER + struct.pack('<QQ', BASE, root_at) + encoded + array + root, array_at


class RelocationTest(unittest.TestCase):
    def test_relocates_pointer_and_preserves_identical_scalar_bits(self):
        release, array_at = fixture(ORIGINAL)
        independent_expected, _ = fixture(REBUILT, scalar=array_at)
        predicted, count = predict_rebuild(release, ORIGINAL, REBUILT)
        self.assertEqual(predicted, independent_expected)
        self.assertEqual(count, 2)  # Array reference in root, plus compact-region root pointer.

    def test_equal_length_root_changes_no_pointers(self):
        release, array_at = fixture(ORIGINAL)
        other_root = '/new/YM/One.lean'
        rebuilt, _ = fixture(other_root, scalar=array_at)
        self.assertEqual(verify_relocation(release, rebuilt, ORIGINAL, other_root), 0)

    def test_rejects_unreachable_path(self):
        release, array_at = fixture(ORIGINAL)
        altered = bytearray(release)
        struct.pack_into('<Q', altered, array_at - BASE + 24, 1)
        with self.assertRaisesRegex(ValueError, 'unreachable'):
            predict_rebuild(altered, ORIGINAL, REBUILT)

    def test_rejects_altered_scalar(self):
        release, array_at = fixture(ORIGINAL)
        changed, _ = fixture(REBUILT, scalar=array_at + 8)
        with self.assertRaisesRegex(ValueError, 'differs'):
            verify_relocation(release, changed, ORIGINAL, REBUILT)

    def test_rejects_changed_reference(self):
        release, array_at = fixture(ORIGINAL)
        changed, _ = fixture(REBUILT, scalar=array_at)
        changed = bytearray(changed)
        struct.pack_into('<Q', changed, len(changed) - 16, BASE + 96)
        with self.assertRaisesRegex(ValueError, 'differs'):
            verify_relocation(release, changed, ORIGINAL, REBUILT)

    def test_rejects_extra_or_missing_byte(self):
        release, array_at = fixture(ORIGINAL)
        rebuilt, _ = fixture(REBUILT, scalar=array_at)
        for malformed in (rebuilt + b'\0', rebuilt[:-1]):
            with self.subTest(length=len(malformed)):
                with self.assertRaisesRegex(ValueError, 'differs'):
                    verify_relocation(release, malformed, ORIGINAL, REBUILT)

    def test_rejects_duplicate_source_path(self):
        release, array_at = fixture(ORIGINAL)
        duplicate = release + release[96:array_at - BASE]
        with self.assertRaisesRegex(ValueError, 'exactly one'):
            predict_rebuild(duplicate, ORIGINAL, REBUILT)

    def test_requires_exact_source_path(self):
        release, _ = fixture(ORIGINAL)
        with self.assertRaisesRegex(ValueError, 'source path object'):
            predict_rebuild(release, '/wrong/YM/One.lean', REBUILT)


if __name__ == '__main__':
    unittest.main()
