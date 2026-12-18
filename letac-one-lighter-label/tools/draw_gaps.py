"""Regenerate the example on the number line. Requires ReportLab."""
from pathlib import Path
from subprocess import check_output
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

for face in ("Regular", "Bold"):
    filename = check_output(["fc-match", "-f", "%{file}", "Liberation Serif:style=" + face], text=True)
    pdfmetrics.registerFont(TTFont("Serif" + face, filename))

out = Path(__file__).resolve().parents[1] / "paper" / "gaps.pdf"
c = Canvas(str(out), pagesize=(386, 63), invariant=1, initialFontName="SerifRegular")
c.setAuthor("twinheterodox")
c.setTitle("The two end gaps for the labels 0, 9, 20 and 29")
c.setCreator("ReportLab")
ink = HexColor("#162D43")
accent = HexColor("#943815")
soft = HexColor("#597187")

def x(i):
    return 19 + i * 12

def label(i, y, s, size=11, color=ink, face="SerifRegular"):
    c.setFillColor(color)
    c.setFont(face, size)
    c.drawCentredString(x(i), y, s)

for a,b in ((0,9),(9,20),(20,29)):
    end = (a == 0 or b == 29)
    c.setStrokeColor(HexColor("#EDD6CD" if end else "#CEDFE6"))
    c.setLineWidth(6)
    c.line(x(a),31,x(b),31)
    label((a+b)/2, 6, "end gap" if end else "middle gap", 10)
c.setStrokeColor(soft)
c.setLineWidth(.65)
c.line(x(0),31,x(29),31)
for i in range(30):
    if i in (0,9,20,29):
        c.setFillColor(ink)
        c.circle(x(i),31,3.8,stroke=0,fill=1)
        label(i,46,str(i),12)
    elif i == 8:
        c.setFillColor(accent)
        p=c.beginPath()
        p.moveTo(x(i),36)
        for dx,dy in ((4,0),(0,-5),(-4,0)):
            p.lineTo(x(i)+dx,31+dy)
        p.close()
        c.drawPath(p,stroke=0,fill=1)
        label(i,12,"8",12,accent,"SerifBold")
    else:
        c.line(x(i),29,x(i),33)
c.showPage()
c.save()
