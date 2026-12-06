const mod=x=>((x%1009)+1009)%1009;
function inv(x){for(let i=1;i<1009;i++)if(mod(x*i)===1)return i;throw Error('not invertible');}
const n=8, ind=Array.from({length:n},(_,j)=>j), z=()=>ind.map(()=>ind.map(()=>0));
const C=z();for(let i=0;i<n;i+=2){C[i][i+1]=1;C[i+1][i]=-1;}
const skew=A=>C.map(row=>A[0].map((_,j)=>mod(row.reduce((r,v,k)=>r+v*A[k][j],0))));
const pf=(A,ls=ind)=>!ls.length?1:mod(ls.slice(1).reduce((r,j,k)=>r+(-1)**k*A[ls[0]][j]*pf(A,ls.slice(1).filter(x=>x!==j)),0));
const block=(D,i,t)=>{
 const a=mod(t*t*inv(1+t*t)), b=mod(t*inv(1+t*t));
 for(let j=0;j<4;j++)D[i+j][i+j]=a;
 for(let j=0;j<2;j++){D[i+j][i+2+j]=(-1)**j*b;D[i+2+j][i+j]=-((-1)**j)*b;}
 return a;
};
let count=0;
for(let t=1;t<=11;t++)for(let u=1;u<=11;u++)for(let r=0;r<7;r++)for(let v=1;v<5;v++){
 let norm=inv(1+r*r),R=z(),a=norm,b=mod(r*r*norm),c=mod(r*norm);
 for(let j=0;j<2;j++){R[j][j]=a;R[4+j][4+j]=b;R[j][4+j]=c;R[4+j][j]=c;}
 for(const singular of [false,true]){
  let D=z(),d=singular?0:block(D,0,t),g=block(D,4,u);
  if(singular){D[2][2]=1;D[3][3]=1;}
  const AD=skew(D.map((row,i)=>row.map((x,j)=>mod(x+v*R[i][j]))));
  if(!ind.every(i=>ind.every(j=>mod(AD[i][j]+AD[j][i])===0)))throw Error('charge skewness');
  const expected=singular?v*a*g:(1+v)*d*g;
  if(pf(AD)!==mod(expected))throw Error([t,u,r,v,singular,pf(AD),mod(expected)]);
  count+=2;
 }
}
console.log(count);
