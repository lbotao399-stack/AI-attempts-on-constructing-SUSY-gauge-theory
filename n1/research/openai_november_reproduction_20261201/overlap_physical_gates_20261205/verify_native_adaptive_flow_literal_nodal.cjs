const p=1009,md=x=>(x%p+p)%p;
let n=0;const ok=x=>{if(!x)throw Error("exact "+n);++n;};
const calc=(cs,x,y,dx,dy)=>{
 let s=0;
 for(const [a,i,j] of cs)if(i>=dx&&j>=dy){
   let ai=a,ii=i,jj=j;
   for(let k=0;k<dx;k++)ai=md(ai*ii--);
   for(let k=0;k<dy;k++)ai=md(ai*jj--);
   for(let k=0;k<ii;k++)ai=md(ai*x);
   for(let k=0;k<jj;k++)ai=md(ai*y);
   s=md(s+ai);
 }
 return s;
};
const iv=x=>{if(!md(x))throw Error("zero");let z=1,a=md(x);for(let k=p-2;k;k>>=1,a=md(a*a))if(k&1)z=md(z*a);return z;};
for(let x=1;x<=29;x++)for(let y=1;y<=31;y++)for(let k=1;k<=12;k++){
 const W=[[1,0,0],[k,1,2],[2*k,2,1],[3,3,2],[5,0,3]];
 const F=[[k,1,1],[6,1,3],[7,3,1],[11,4,4],[1,0,2]];
 const w=calc(W,x,y,0,0);if(!w)continue;
 const fx=calc(F,x,y,1,0),fy=calc(F,x,y,0,1),a=iv(w),u=md(a*fy),v=md(-a*fx);
 ok(md(w*u-fy)===0&&md(w*v+fx)===0);
 // Product-rule divergence with the actual conditional density.
 const dxw=calc(W,x,y,1,0),dyw=calc(W,x,y,0,1),dxy=calc(F,x,y,1,1);
 const ux=md(a*dxy-a*a*dxw*fy),vy=md(-a*dxy+a*a*dyw*fx);
 ok(md(dxw*u+w*ux+dyw*v+w*vy)===0);
}
for(let D=2n;D<=18n;D++)for(let r=1n;r<D;r++)for(let a=1n;a<=18n;a++)for(let b=1n;b<=17n;b++)for(let p=1n;p<=4n;p++){
 // Exact action ∫|d(w^(1/p))|^p for a piecewise linear
 // (a -> 0 at r/D -> b) root-density path.
 const z=a<b?a:b,l=r**(p-1n),h=(D-r)**(p-1n);
 const M=D**(p-1n)*(a**p*h+b**p*l);
 ok(2n**p*z**p*l*h<=M);
 if(a===b&&2n*r===D)ok(2n**p*z**p*l*h===M);
}
console.log(n+" exact true weighted-stream divergence and nodal path-action checks");
