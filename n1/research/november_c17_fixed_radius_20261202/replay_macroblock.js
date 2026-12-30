"use strict";
const check=(p,s)=>{if(!p)throw new Error(s)};
function sees(path){let x=0,y=0,hits=0;for(const e of path){
 if(e==="N"&&x===3&&y===0)hits++;
 if(e==="S"&&x===3&&y===1)hits--;
 if(e==="E")x++;if(e==="W")x--;if(e==="N")y++;if(e==="S")y--;
} check(x===2&&y===1,"endpoint");return hits}
const direct=["EEN","ENE","NEE"], hierarchy=["EEEWN","EEENW"];
check(direct.every(p=>sees(p)===0),"direct paths");
check(hierarchy.map(sees).join(",")==="0,1","hierarchy paths");
for(const n of [2n,4n,11n,64n,1000n,100000n]){
 // u = (n^2-1,2n,0,0)/(n^2+1), quaternion representation.
 const a=n*n-1n,b=2n*n,d=n*n+1n;
 check(a*a+b*b===d*d,"unit quaternion");
 // On v=e2, Ad(u) v=(cos 2alpha)e2+(sin 2alpha)e3.
 const c=a*a-b*b, s=2n*a*b, den=d*d;
 check(c*c+s*s===den*den&&s!==0n,"nontrivial adjoint rotation");
 // Q9H(v_e-v_0)=(R-I)v/(2*81), Q9D(v_e-v_0)=0.
 const H=[c-den,s],D=[0n,0n];
 check(H[1]!==D[1],"lost direction");
 // The reverse direction subtracts (I+R)v/2 at the center.
 check((den-c)!==0n,"reverse lost direction");
}
