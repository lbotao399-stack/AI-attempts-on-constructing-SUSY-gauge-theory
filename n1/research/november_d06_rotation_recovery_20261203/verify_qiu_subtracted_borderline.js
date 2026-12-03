"use strict";
const ck=(h,m)=>{if(!h)throw Error(m)};
const es=(x)=>{let a=[1n,0n,0n,0n,0n];for(const y of x)for(let j=4;j>=1;j--)a[j]+=y*a[j-1];return a};
function det(M){let a=M.map(x=>x.slice()),old=1n,sgn=1n;for(let j=0;j<a.length-1;j++){let k=j;while(k<a.length&&a[k][j]===0n)k++;if(k===a.length)return 0n;if(k!==j){[a[k],a[j]]=[a[j],a[k]];sgn=-sgn}let pivot=a[j][j];for(let r=j+1;r<a.length;r++){for(let s=j+1;s<a.length;s++){let v=pivot*a[r][s]-a[r][j]*a[j][s];ck(v%old===0n,"Bareiss exact");a[r][s]=v/old}a[r][j]=0n}old=pivot}return sgn*a[a.length-1][a.length-1]}
let span=0,pair=0,axial=0,diagonal=0,extract=0,rebase=0;
for(let a=0;a<9;a++)for(let b=a+1;b<10;b++)for(let c=b+1;c<11;c++)for(let d=c+1;d<12;d++){
 let x=[a,b,c,d].map(BigInt),M=[],V=1n;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){let s=x[i]+x[j],t=x[i]*x[j];M.push([1n,s,t,s*s,s*t,t*t]);V*=x[j]-x[i]}
 ck(det(M)===-V*V,"six pair-direction quadrics span");span++;
}
for(let a=0n;a<=5n;a++)for(let b=0n;b<=5n;b++)for(let c=0n;c<=5n;c++)for(let d=0n;d<=5n;d++){
 let E=es([a,b,c,d]),v=a*b,t=a+b,s=c+d,w=c*d;
 ck(E[2]===v+t*s+w&&E[3]===v*s+t*w&&E[4]===v*w,"pair elementary symmetry");pair++;
}
for(let p=-10n;p<=10n;p++)for(let L=1n;L<=7n;L++)for(let r=2;r<=4;r++){
 let n=BigInt(r),Y=[...Array(3)].map((_,i)=>i<r-1?L:0n),T=BigInt(r-1)*L,z=p-T;
 const E=es([z,...Y]);ck(E[r]===z*L**BigInt(r-1),"axial highest e_r");if(p<=0n)ck(E[r]<0n,"axial sign");axial++;
 let U=es([r>=3?L:0n,r>=4?L:0n]),disp=4n*U[r]+4n*(z+L)*U[r-1]+(z-L)**2n*U[r-2];
 ck(disp===(p-n*L)**2n*L**BigInt(r-2),"diagonal highest e_r");
 if(p<=0n)ck(disp>0n,"diagonal sign");diagonal++;
}
for(let t=1n;t<=5n;t++)for(let p=4n*t;p<=4n*t+5n;p++)for(let k=0n;k<=11n;k++){
 let cs=[k+2n,3n*k-7n,11n-k,2n*k-4n];const value=Y=>{let T=Y.reduce((a,b)=>a+b,0n),E=es([p-T,...Y]);return cs[0]+cs[1]*E[2]+cs[2]*E[3]+cs[3]*E[4]};
 let c0=value([0n,0n,0n]),D2=t*(p-t),c2=(value([t,0n,0n])-c0)/D2;
 let E3=es([p-2n*t,t,t,0n]),c3=(value([t,t,0n])-c0-c2*E3[2])/(t*t*(p-2n*t));
 let E4=es([p-3n*t,t,t,t]),c4=(value([t,t,t])-c0-c2*E4[2]-c3*E4[3])/(t*t*t*(p-3n*t));
 ck(cs.every((v,i)=>v===[c0,c2,c3,c4][i]),"triangle coefficient extraction");extract++;
}
for(let u=-5n;u<=2n;u++)for(let A=3n;A<=7n;A++)for(let P=8n;P<=13n;P++){
 let lhs=(P-A)**2n, rhs=(A-u)**2n-(P-u)*(A-u)+(P-A)*(P-u);
 ck(lhs===rhs,"subtracted transform rebase after common denominator");rebase++;
}
console.log(`PASS HessianSpan=${span} pair=${pair} axial=${axial} diagonal=${diagonal} triangular=${extract} rebase=${rebase}`);
