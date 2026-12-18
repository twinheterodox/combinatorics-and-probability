"""Recreate the optional vector figure with ReportLab 5.1.3."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor, white

output = Path(__file__).resolve().parents[1] / "paper" / "crossing.pdf"
c = Canvas(str(output), pagesize=(380,117), invariant=1, pageCompression=1)
c.setTitle("Crossing two representations")
c.setAuthor("twinheterodox")
c.setCreator("ReportLab")
ink = HexColor("#162A42")
navy = HexColor("#1B5285")
teal = HexColor("#05756A")
for origin, heading, swap in [(0,"Sum 9",True),(194,"Difference −2",False)]:
    x0,x1 = origin+42, origin+144
    c.setFillColor(ink)
    c.setFont("Helvetica-Bold",12)
    c.drawCentredString(origin+93,104,heading)
    c.setFont("Helvetica",10)
    for x, name in [(x0,"First die"),(x1,"Second die")]:
        c.drawCentredString(x,86,name)
    c.setLineWidth(1.9)
    for i, color in enumerate([navy,teal]):
        c.setStrokeColor(color)
        c.setDash([5,2] if i else [])
        c.line(x0,[62,18][i], x1, [62,18][i ^ swap])
    c.setDash([])
    c.setLineWidth(1.1)
    c.setStrokeColor(ink)
    c.setFont("Helvetica",12)
    for x, labels in [(x0,["2","5"]), (x1,["4","7"])]:
        for y, label in zip([62,18],labels):
            c.setFillColor(white)
            c.circle(x,y,12,stroke=1,fill=1)
            c.setFillColor(ink)
            c.drawCentredString(x,y-4.2,label)
c.showPage()
c.save()
