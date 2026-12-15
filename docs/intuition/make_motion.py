"""Two triples of repeated vectors.

Install Pillow and run python make_motion.py to rebuild motion.gif beside this file.
"""

from collections import Counter
from itertools import permutations
from math import comb, cos, factorial, tau
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY, TEXT, MUTED, GRID = "#0B192B", "#FFF4DD", "#A9BDCF", "#274157"
TEAL, AMBER, CORAL = "#49DBCF", "#FFC85A", "#FF8776"


@lru_cache(None)
def face(size, style):
    choices = {
        "regular": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    for name in choices[style]:
        try:
            return ImageFont.truetype(name, size * S)
        except OSError:
            pass
    raise OSError("Please install Segoe UI and Consolas, or DejaVu Sans and Mono.")


def label(d, x, y, text, size, color=TEXT, style="regular", anchor="mm"):
    d.text((round(x*S), round(y*S)), text, font=face(size, style),
           fill=color, anchor=anchor)


def line(d, points, color, width=1):
    d.line([(round(x*S), round(y*S)) for x, y in points],
           fill=color, width=round(width*S), joint="curve")


def dot(d, x, y, r, color):
    d.ellipse(tuple(round(p*S) for p in (x-r, y-r, x+r, y+r)), fill=color)


def box(d, x1, y1, x2, y2, r, fill, border=None, width=1):
    d.rounded_rectangle(tuple(round(p*S) for p in (x1, y1, x2, y2)),
                        round(r*S), fill=fill, outline=border, width=round(width*S))


# Count permutations by the number j of rows leaving the first triple.
UNIT = factorial(3)**2
COUNTS = Counter(sum(j >= 3 for j in p[:3]) for p in permutations(range(6)))
assert COUNTS == {j: UNIT*comb(3, j)**2 for j in range(4)}
assert sum(COUNTS.values()) == factorial(6)


def gram(d, r):
    # A = [[J, rJ], [rJ, J]], with J the 3-by-3 all-ones matrix.
    # Combine two unit vectors (1, 0) and (r, sqrt(1-r^2)).
    for a in range(2):
        for b in range(2):
            x, y = 47 + 130*b, 67 + 130*a
            color = TEAL if a == b else AMBER
            box(d, x, y, x+121, y+121, 10, "#122A40", color, 1.5)
            for i in range(3):
                for j in range(3):
                    cx, cy = x+23+37*i, y+23+37*j
                    dot(d, cx, cy, 11, GRID)
                    value = 1 if a == b else r
                    if value > 0:
                        dot(d, cx, cy, 11*value**0.5, color)
    label(d, 172, 350, "Within a group    1", 19, TEAL)
    label(d, 172, 382, f"Between groups    r = {r:.3f}", 19, AMBER)


def draw_frame(d, phase):
    # Pause briefly at orthogonal and identical vectors.
    phase = (phase + 1/3) % 1
    t = min(1.0, max(0.0, (1 - abs(2*phase - 1) - 0.1)/0.8))
    r = round((1 - cos(tau*t/2))/2, 3)
    gram(d, r)
    label(d, 172, 31, "Two sets of copies", 23, TEXT, "bold")
    line(d, [(339, 25), (339, 396)], GRID, 1.5)
    label(d, 367, 31, "Rows crossing each way", 23, TEXT, "bold", "lm")
    label(d, 798, 33, "Weight", 17, MUTED, "bold", "rm")

    pieces = []
    for j in range(4):
        y = 87 + j*57
        color = TEAL if j in (0, 3) else CORAL
        label(d, 367, y, f"j = {j}", 20, color, "mono", "lm")
        weight = r**(2*j)
        copies = COUNTS[j] // UNIT
        pieces.append(copies * weight)
        for i in range(copies):
            x = 453 + i*30
            dot(d, x, y, 12, GRID)
            dot(d, x, y, 10, NAVY)
            if weight > 0.0001:
                dot(d, x, y, 11*weight**0.5, color)
        label(d, 799, y, f"{pieces[j]:.3f}", 21, color, "mono", "rm")

    total, whole = sum(pieces), pieces[0] + pieces[3]
    assert abs(total - (1 + 9*r**2 + 9*r**4 + r**6)) < 1e-10
    assert total + 1e-12 >= 1 + r**4 >= whole - 1e-12
    line(d, [(367, 301), (799, 301)], GRID, 1.5)
    label(d, 367, 333, "Whole blocks only", 20, TEAL, "bold", "lm")
    label(d, 799, 333, f"{whole:.3f}", 24, TEAL, "mono", "rm")
    label(d, 367, 379, "All matchings", 20, TEXT, "bold", "lm")
    label(d, 799, 379, f"{total:.3f}", 24, TEXT, "mono", "rm")


def render(count=96):
    frames = []
    for i in range(count):
        img = Image.new("RGB", (W*S, H*S), NAVY)
        draw_frame(ImageDraw.Draw(img), i / count)
        frames.append(img.resize((W, H), Image.Resampling.LANCZOS))
    # A single palette keeps stationary lines and text stable between frames.
    sample = Image.new("RGB", (W, H*6))
    for j in range(6):
        sample.paste(frames[j*count//6], (0, j*H))
    palette = sample.quantize(colors=128)
    frames = [im.quantize(palette=palette, dither=Image.Dither.NONE) for im in frames]
    path = Path(__file__).with_name("motion.gif")
    frames[0].save(path, save_all=True, append_images=frames[1:],
                   duration=70, loop=0, disposal=1, optimize=True)


if __name__ == "__main__":
    render()
