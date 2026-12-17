"""Exercise the rendered site with the runner's Chrome and Playwright."""

from pathlib import Path
from playwright.sync_api import sync_playwright, expect


def exercise(browser, width):
    page = browser.new_page(viewport={"width": width, "height": 920})
    errors = []
    page.on("pageerror", lambda e: errors.append(str(e)))
    page.goto(Path("site/index.html").resolve().as_uri())
    assert not errors, errors
    ids = page.locator("[id]").evaluate_all("els => els.map(el => el.id)")
    assert len(ids) == len(set(ids)), "duplicate DOM identifier"
    expect(page.locator("#grid tr")).to_have_count(10)
    assert page.evaluate("document.documentElement.scrollWidth") <= width

    def check(table, expected):
        cells = page.locator(f"#{table}-body td")
        print(width, table, cells.all_text_contents(), flush=True)
        expect(cells).to_have_text(expected)

    check("package", ["816", "47", "64", "18", "0", "57"])
    check("scheduler", ["4,056", "2,174", "714", "416", "726", "26"])
    page.select_option("#scheduler-choice", "HeftScheduler")
    check("scheduler", ["104", "88", "16", "0", "0", "0"])
    page.select_option("#package-choice", "python-attrs/attrs")
    check("package", ["215", "9", "15", "4", "0", "15"])
    page.select_option("#scheduler-choice", "SMTScheduler")
    expect(page.locator("#quality")).to_contain_text("No valid returns")
    assert not errors, errors
    page.close()


with sync_playwright() as api:
    browser = api.chromium.launch(channel="chrome", args=["--no-sandbox"])
    for width in (390, 1360):
        exercise(browser, width)
    browser.close()
