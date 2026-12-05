let n=0;
function m(a,b){let [w,x,y,z]=a,[W,X,Y,Z]=b;return [w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W];}
for(let d=1;d<=30;d++)for(let r=-8;r<=8;r++)for(let j=-8;j<=8;j++){
let a=[r,d,j,r+j],b=[j,r,d,j-r], R=[d,r,0,0],Rb=[d,-r,0,0],den=d*d+r*r;
const actual=m(m(m(R,a),Rb),b)[0];
const aa=a[0]*b[0]-a[1]*b[1],c= -a[2]*b[2]-a[3]*b[3],s=a[3]*b[2]-a[2]*b[3];
if(actual!==den*aa+(d*d-r*r)*c+2*d*r*s)throw Error("exact seam Fourier");
if(c*c+s*s!==(a[2]**2+a[3]**2)*(b[2]**2+b[3]**2))throw Error("transverse amplitude");
n++;
}
console.log(n);