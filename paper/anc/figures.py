"""Generate the prior comparison with ReportLab from the proved formulas."""
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from pathlib import Path


folder=Path(__file__).resolve().parent
font_folder=Path(reportlab.__file__).parent/'fonts'
pdfmetrics.registerFont(TTFont('Vera',str(font_folder/'Vera.ttf')))
pdfmetrics.registerFont(TTFont('VeraBd',str(font_folder/'VeraBd.ttf')))
ink='#172e41'
gray='#435469'
grid='#d4dfe2'
teal='#006b67'
blue='#214981'
rust='#a23b12'
shade='#def1ed'
W,H=266,178
left,right,top,bottom=40,256,169,35
def label(c,x,y,t,col=ink,size=9,anchor='center',bold=False):
    c.setFillColor(HexColor(col))
    c.setFont('VeraBd' if bold else 'Vera',size*.94)
    {'center':c.drawCentredString,'left':c.drawString,'right':c.drawRightString}[anchor](x,y,t)
def stroke(c,x1,y1,x2,y2,col,width=1,dash=()):
    c.setDash(list(dash))
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(col))
    c.line(x1,y1,x2,y2)
    c.setDash([])
def axes(canvas,X,Y,xs,ys,xname,yname):
    for x,s in xs:
        u=X(x)
        stroke(canvas,u,bottom,u,top,grid,.4)
        stroke(canvas,u,bottom,u,bottom-2.5,gray,.65)
        label(canvas,u,bottom-12,s,gray,8.5)
    for y,s in ys:
        u=Y(y)
        stroke(canvas,left,u,right,u,grid,.4)
        stroke(canvas,left-2.5,u,left,u,gray,.65)
        label(canvas,left-5,u-2.9,s,gray,8.5,'right')
    stroke(canvas,left,bottom,right,bottom,ink,.65)
    stroke(canvas,left,bottom,left,top,ink,.65)
    label(canvas,(left+right)/2,6,xname)
    canvas.saveState()
    canvas.translate(8.5,(top+bottom)/2)
    canvas.rotate(90)
    label(canvas,0,0,yname)
    canvas.restoreState()
def key(c,x,y,col,t,dash=()):
    stroke(c,x,y+2.5,x+15,y+2.5,col,1.65,dash)
    label(c,x+19,y,t,col,8.7,'left',True)
def priors():
    c=Canvas(str(folder/'priors.pdf'),pagesize=(W,H),invariant=1,initialFontName='Vera')
    c.setTitle('Exact zero-alarm score for two auxiliary priors')
    X=lambda x:left+(right-left)*x
    Y=lambda y:bottom+(top-bottom)*(y-.76)/.24
    axes(c,X,Y,[(n/5,f'{n/5:.1f}') for n in range(6)],
             [(n/100,f'{n/100:.2f}') for n in [80,85,90,95,100]],
             'Auxiliary error budget V','Maximum score at M = 0')
    a=0.7836705412163728  # rounded value of the zero-cost maximum at gamma=1/5
    stroke(c,X(0),Y(a),X(1),Y(1),blue,1.8,(5,2))
    stroke(c,X(0),Y(a),X(.2),Y(.875),rust,1.65)
    stroke(c,X(.2),Y(.875),X(1),Y(1),rust,1.65)
    c.setFillColor(HexColor(rust))
    c.circle(X(.2),Y(.875),2.6,fill=1,stroke=0)
    label(c,X(.2)-3,Y(.875)+6,'7/8',rust,8.4,'right',True)
    c.setFillColor(HexColor('#ffffff'))
    c.rect(44,135,91,29,fill=1,stroke=0)
    key(c,48,153,rust,'Priors 1/5, 4/5')
    key(c,48,139,blue,'Priors 1/2, 1/2',(5,2))
    c.showPage()
    c.save()


def budgets():
    """Each panel uses its own vertical range. m in ppm, v in percent."""
    c=Canvas(str(folder/'operating.pdf'),pagesize=(280,220),invariant=1,initialFontName='Vera')
    c.setTitle('Sufficient monitor rates at fixed decoding and exclusion losses')
    for d,A,B,C,m,v,base,scale in [
        (3,1173850841/1500000000,6.75136,.1092267,50,.30,129,1.8),
        (8,30289122496741/38700000000000,4.42213,.680260245,100,.05,35,.27)]:
        limit=.78434-A
        X=lambda x:48+212*x/400
        Y=lambda y:base+65*y/scale
        path=c.beginPath()
        path.moveTo(X(0),Y(0))
        path.lineTo(X(limit/B*1e6),Y(0))
        path.lineTo(X(0),Y(limit/C*100))
        path.close()
        c.setFillColor(HexColor('#D6EEEA'))
        c.drawPath(path,fill=1,stroke=0)
        for x in range(0,401,100):
            stroke(c,X(x),base,X(x),base+65,grid,.4)
            if d==8: label(c,X(x),base-11,str(x),gray,8.5)
        for i in range(4):
            y=scale*i/3
            stroke(c,X(0),Y(y),X(400),Y(y),grid,.4)
            label(c,X(0)-5,Y(y)-2.5,('%g'%y),gray,8.2,'right')
        stroke(c,X(0),base,X(400),base,ink,.65)
        stroke(c,X(0),base,X(0),base+65,ink,.65)
        stroke(c,X(0),Y(limit/C*100),X(limit/B*1e6),base,teal,1.55)
        label(c,48,base+72,'d = '+str(d),ink,9,'left',True)
        label(c,260,base+72,'Design point  (%s, %g%%)'%(m,v),rust,8.6,'right',True)
        c.setFillColor(HexColor(rust))
        c.circle(X(m),Y(v),2.6,fill=1,stroke=0)
    label(c,154,6,'Game alarms per million game monitor trials',ink,9)
    c.saveState()
    c.translate(10,113)
    c.rotate(90)
    label(c,0,0,'Auxiliary error (%)',ink,9)
    c.restoreState()
    c.showPage()
    c.save()
if __name__=='__main__':
    priors()
    budgets()
