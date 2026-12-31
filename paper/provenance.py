"""Distinguish unchanged source text from an unchanged project import tree."""
from collections import Counter, deque
from functools import cache
from pathlib import Path
import sys

from check_november import FORMAL, require
from check_release import manifest, sha

sys.path.insert(0, str(FORMAL))
import port


class Origins:
    """Classify source files, independently of whether a proof uses their declarations."""

    def __init__(self, root, graph):
        self.project = root / "project"
        self.graph = graph
        self.original = manifest(root / "upstream", port.PIN["commit"])
        self.stripped = set(port.unused())

    @cache
    def direct(self, file):
        path = Path(file)
        src = port.source(path)
        if file in self.stripped:
            return "imports-only"
        if str(src) not in self.original:
            require((port.OVERLAY / path).is_file(), f"unknown input: {file}")
            return "new"
        if src != path:
            return "adapted"
        if sha((self.project / file).read_bytes()) != self.original[file]:
            return "edited"
        return "unchanged"

    @cache
    def kind(self, file):
        direct = self.direct(file)
        if direct != "unchanged":
            return direct
        if all(self.kind(child) == "original" for child in self.graph[file]):
            return "original"
        return "unchanged-with-changed-import"

    def counts(self, files):
        return dict(sorted(Counter(map(self.kind, files)).items()))

    def trace(self, file):
        """Shortest path through unchanged files to a change, or no such path."""
        seen = {file}
        todo = deque([[file]])
        while todo:
            path = todo.popleft()
            last = path[-1]
            if self.direct(last) != "unchanged":
                return path
            for child in sorted(self.graph[last]):
                if child not in seen:
                    seen.add(child)
                    todo.append([*path, child])
        return []
