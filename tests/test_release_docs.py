"""Keep release summaries aligned with registered machines without requiring LaTeX or Lean."""
import re
from pathlib import Path

from bb.repo import ROOT, all_problems, load_problem

ROOT_PATH = Path(ROOT)


def table_before_label(text, label):
    return text.split(r"\label{" + label + "}", 1)[0].rsplit(r"\begin{table}", 1)[1]


def test_paper_hand_table_matches_current_verified_metadata():
    """The paper's placement tables report the smallest Lean-verified machine per problem; smaller tested candidates are listed separately."""
    text = (ROOT_PATH / "paper/sections/05-placements.tex").read_text(encoding="utf-8")
    table = table_before_label(text, "tab:hand-placements")
    names = {
        "legendre": "Legendre's conjecture",
        "oppermann": "Oppermann's conjecture",
        "oddperfect": "No odd perfect number",
        "quasiperfect": "No quasiperfect number",
        "odd_multiperfect": "No odd multiperfect number",
        "almost_perfect": "No odd almost-perfect number",
        "goldbach_other": "Goldbach's other conjecture",
        "lemoine": "Lemoine's conjecture",
        "weak_collatz": "Weak Collatz conjecture",
        "brocard": "Brocard's problem",
        "markov": "Markov uniqueness conjecture",
        "giuga": "Giuga's conjecture",
        "zaremba": "Zaremba's conjecture",
    }
    assert set(names) == {p.name for p in all_problems() if p.best_verified() is not None}
    for problem, label in names.items():
        placement = load_problem(problem).best_verified()
        assert placement is not None and placement.method == "hand"
        assert re.search(re.escape(label) + r"\s*&\s*" + str(placement.states) + r"\s*&", table)
    assert "Goldbach's conjecture" not in table and "Goldbach conjecture" not in table


def test_paper_lists_every_smaller_tested_candidate():
    """A tested hand machine smaller than the verified one must appear in the paper's candidates table with its count, never in the verified tables."""
    text = (ROOT_PATH / "paper/sections/05-placements.tex").read_text(encoding="utf-8")
    verified_table = table_before_label(text, "tab:hand-placements")
    ladder = table_before_label(text, "tab:ladder")
    labels = {"legendre": "Legendre's conjecture", "oppermann": "Oppermann's conjecture", "lemoine": "Lemoine's conjecture", "giuga": "Giuga's conjecture"}
    found = 0
    for p in all_problems():
        v = p.best_verified()
        if v is None:
            continue
        for pl in p.placements:
            if pl.status == "tested" and pl.symbols == 2 and pl.states < v.states:
                found += 1
                label = re.escape(labels[p.name])
                candidates = table_before_label(text, "tab:candidates")
                assert re.search(label + r"\s*&\s*" + str(pl.states) + r"\s*&\s*" + str(v.states) + r"\s*&", candidates), (p.name, pl.id)
                assert not re.search(label + r"\s*&\s*" + str(pl.states) + r"\s*&", verified_table), (p.name, pl.id)
                assert not re.search(str(pl.states) + r"\s*&\s*" + label + r"\s*&", ladder), (p.name, pl.id)
    if found == 0:
        assert r"\label{tab:candidates}" not in text, "no smaller tested candidate exists; drop the candidates table"


def test_current_hand_paths_in_problem_appendix_exist():
    text = (ROOT_PATH / "paper/sections/A-problems.tex").read_text(encoding="utf-8")
    section = text.split(r"\end{center}", 1)[0]
    paths = re.findall(re.escape(r"\path{") + r"([^}]+/machines/[^}]+)\}", section)
    assert len(paths) == 13
    for path in paths:
        assert (ROOT_PATH / "problems" / path).is_file(), path


def test_paper_tested_table_and_ladder_match_current_metadata():
    names = {
        "lehmer": "Lehmer's totient problem",
        "fermat": "Fermat's Last Theorem",
        "cuboid": "Perfect cuboid",
        "erdos_straus": r"Erd\H{o}s--Straus conjecture",
    }
    current = {p.name: p.best() for p in all_problems() if p.name != "goldbach" and p.best_verified() is None}
    assert set(names) == set(current)
    assert all(pl.status == "tested" for pl in current.values())
    text = (ROOT_PATH / "paper/sections/05-placements.tex").read_text(encoding="utf-8")
    table = table_before_label(text, "tab:placements")
    ladder = table_before_label(text, "tab:ladder")
    for name, label in names.items():
        placement = current[name]
        prefix = re.escape(label) + r"\s*&\s*" + str(placement.states) + r"\s*&"
        assert re.search(prefix, table), (name, placement.states)
        method = "hand-built" if placement.method == "hand" else "compiled"
        assert re.search(str(placement.states) + r"\s*&\s*" + re.escape(label)
                         + r"\s*&\s*this paper, " + method + r"\s*&\s*\\st\{tested\}", ladder), name
        if placement.method == "hand":
            assert re.search(prefix + r"\s*---\s*&\s*---\s*&\s*---\s*&", table), name


def test_current_tested_appendix_paths_replace_superseded_tables():
    text = (ROOT_PATH / "paper/sections/A-problems.tex").read_text(encoding="utf-8")
    section = text.split(r"\subsection{Current tested machines}", 1)[1].split(r"\end{center}", 1)[0]
    paths = re.findall(re.escape(r"\path{") + r"([^}]+/machines/[^}]+)\}", section)
    expected = {f"{p.name}/{p.best().machine}" for p in all_problems()
                if p.name != "goldbach" and p.best_verified() is None}
    assert len(paths) == len(expected) and set(paths) == expected
    for path in paths:
        assert (ROOT_PATH / "problems" / path).is_file(), path


def test_tested_hand_summaries_are_not_presented_as_verified():
    """Problems without a verified machine are all compilations; the README's verified table lists verified counts, not smaller candidates."""
    unverified = [p for p in all_problems() if p.name != "goldbach" and p.best_verified() is None]
    assert unverified and all(p.best().method == "tmbuilder" for p in unverified)
    root = (ROOT_PATH / "README.md").read_text(encoding="utf-8")
    for name, title in (("giuga", "Giuga"), ("zaremba", "Zaremba"), ("legendre", "Legendre"), ("oppermann", "Oppermann"), ("lemoine", "Lemoine")):
        placement = load_problem(name).best_verified()
        assert (placement.method, placement.status) == ("hand", "verified")
        assert re.search(re.escape(title) + r"[^|\n]*\|\s*" + str(placement.states) + r"\s*\|\s*`lean/BBRank/", root), name


def test_paper_excludes_goldbach_and_old_machine_inventories():
    files = [ROOT_PATH / "paper/main.tex", ROOT_PATH / "paper/references.bib",
             *sorted((ROOT_PATH / "paper/sections").glob("*.tex"))]
    text = "\n".join(path.read_text(encoding="utf-8") for path in files)
    normalized = text.replace("{", "").replace("}", "").lower()
    assert "goldbach" not in normalized.replace("goldbach's other conjecture", "").replace("sur une assertion de goldbach", "").replace("a lesser-known goldbach conjecture", "").replace("goldbachother42", "").replace("goldbach_other", "")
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
