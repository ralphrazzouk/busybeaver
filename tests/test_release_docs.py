"""Keep release summaries aligned with registered machines without requiring LaTeX or Lean."""
import re
from pathlib import Path

from bb.repo import ROOT, load_problem

ROOT_PATH = Path(ROOT)


def table_before_label(text, label):
    return text.split(r"\label{" + label + "}", 1)[0].rsplit(r"\begin{table}", 1)[1]


def test_paper_hand_table_matches_current_verified_metadata():
    text = (ROOT_PATH / "paper/sections/05-placements.tex").read_text(encoding="utf-8")
    table = table_before_label(text, "tab:hand-placements")
    names = {
        "legendre": "Legendre's conjecture",
        "oddperfect": "No odd perfect number",
        "weak_collatz": "Weak Collatz conjecture",
        "brocard": "Brocard's problem",
        "markov": "Markov uniqueness conjecture",
    }
    for problem, label in names.items():
        placement = load_problem(problem).best()
        assert placement is not None and placement.method == "hand" and placement.status == "verified"
        assert re.search(re.escape(label) + r"\s*&\s*" + str(placement.states) + r"\s*&", table)
    assert "Goldbach" not in table


def test_current_hand_paths_in_problem_appendix_exist():
    text = (ROOT_PATH / "paper/sections/A-problems.tex").read_text(encoding="utf-8")
    section = text.split(r"\end{center}", 1)[0]
    paths = re.findall(re.escape(r"\path{") + r"([^}]+/machines/[^}]+)\}", section)
    assert len(paths) == 5
    for path in paths:
        assert (ROOT_PATH / "problems" / path).is_file(), path


def test_paper_excludes_goldbach_and_old_machine_inventories():
    files = [ROOT_PATH / "paper/main.tex", ROOT_PATH / "paper/references.bib",
             *sorted((ROOT_PATH / "paper/sections").glob("*.tex"))]
    text = "\n".join(path.read_text(encoding="utf-8") for path in files)
    normalized = text.replace("{", "").replace("}", "").lower()
    assert "goldbach" not in normalized
    sections = "\n".join(path.read_text(encoding="utf-8") for path in (ROOT_PATH / "paper/sections").glob("*.tex"))
    assert not re.search(r"Brocard(?:50|98|114)|OddPerfect(?:30|34|43|96|116|121)|Legendre(?:97|129)|WeakCollatz(?:51|101)|Markov(?:140|156)|Machine73", sections)
    abstract = (ROOT_PATH / "paper/sections/00-abstract.tex").read_text(encoding="utf-8").lower()
    assert all(word not in abstract for word in ("predecessor", "historical", "earlier", "withdrawn", "$19$"))


def test_paper_cross_references_are_defined_and_labels_unique():
    files = [ROOT_PATH / "paper/main.tex", *sorted((ROOT_PATH / "paper/sections").glob("*.tex"))]
    text = "\n".join(path.read_text(encoding="utf-8") for path in files)
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    assert len(labels) == len(set(labels))
    references = {item.strip() for group in re.findall(r"\\(?:Cref|cref|ref|eqref)\{([^}]+)\}", text) for item in group.split(",")}
    assert references <= set(labels), sorted(references - set(labels))


def test_distributed_notices_have_the_referenced_license_texts():
    notice = (ROOT_PATH / "licenses/README.md").read_text(encoding="utf-8")
    paths = re.findall(r"`(licenses/[^`]+)`", notice)
    assert len(set(paths)) == 3
    for path in paths:
        assert (ROOT_PATH / path).is_file(), path
        assert len((ROOT_PATH / path).read_text(encoding="utf-8")) > 500
    ignored = (ROOT_PATH / ".gitignore").read_text(encoding="utf-8").splitlines()
    assert not {"licenses/", "/licenses/", "licenses/README.md", "/licenses/README.md"}.intersection(ignored)
